/-
# Printing the core's terms in the language's notation

What the elaborator derives — a claim's errors, its simulator, a pipeline's composite — is a term of
the core. Plain Lean prints it by name, and should: notation there would collide with Mathlib's. A
reader of a specification wants the same term in the language's notation:

| core | printed |
|---|---|
| `Converter.comp α β` | `α ; β` — `β` stacked on `α` |
| `Converter.comp α D`, `D` a distinguisher | `D ↩ α` — `α` absorbed into `D` |
| `Converter.par α β`, `parL α _`, `parR _ β`, `act α _` | `α ‖ β`, `α ‖ id`, `id ‖ β`, `α ‖ id` |
| `Converter.pair X Y` | `[X, Y]` |
| `Converter.realWorld R π` | `R ; π` |
| `Converter.pow α n`, `Converter.powS X n` | `α ^ n`, `X ^ n` |
| `Converter.relay ρ` | dropped where it is composed with something: a relay only moves ports |
| `Converter.id _`, `idle _`, `absorbR W _ _` | `id`, `idle`, `W` |

A declaration applied to the parameters it is stated under is printed by its name alone, and type
arguments as Lean prints them: `WIRE (M × S)`. The printer is for reading; its output is not meant
to be parsed back.
-/
import ACLang.Target.Pow.Defs
import ACLang.Target.Compose
import ACLang.Adaptive.Takeover.Defs

namespace ACLang.Elab

open Lean Meta

/-- How tightly a printed term binds: a part is parenthesized when it binds looser than its place
needs. -/
abbrev Prec := Nat

/-- Binding power of a stack, `α ≫ β`. -/
def precStack : Prec := 55
/-- Binding power of an absorption. -/
def precAbsorb : Prec := 60
/-- Binding power of a side-by-side composition, `α ‖ β`. -/
def precPar : Prec := 65
/-- Binding power of an application. -/
def precApp : Prec := 90
/-- Binding power of an atom. -/
def precMax : Prec := 1024

/-- `f`, parenthesized if it binds looser than `need`. -/
def paren (need : Prec) (f : Format × Prec) : Format :=
  if f.2 < need then Format.paren f.1 else f.1

/-- Is `e` a distinguisher: a converter into the verdict interface? -/
def isDistinguisher (e : Expr) : MetaM Bool := do
  let ty ← whnfR (← inferType e)
  return ty.isAppOf ``AC.Converter && (ty.getAppArgs.back?.any (·.isAppOf ``AC.Interface.verdict))

mutual

/-- **Print a core term in the language's notation.** `params` are the free variables the
declaration is stated under: arguments that are exactly those are not printed. -/
partial def printAt (params : Array Expr) (e : Expr) : MetaM (Format × Prec) := do
  let e ← instantiateMVars e
  match e with
  | .lam .. => lambdaTelescope e fun xs b => do
    let names ← xs.mapM fun x => return (← printAt params x).1
    return (Format.joinSep names.toList " " ++ " ↦ " ++ (← printAt params b).1, 0)
  | .fvar x =>
    if ← isDistinguisher e then return ("D", precMax)
    return (format (← x.getUserName).eraseMacroScopes, precMax)
  | .mdata _ b => printAt params b
  | .letE _ _ v b _ => printAt params (b.instantiate1 v)
  | _ =>
  let args := e.getAppArgs
  let some c := e.getAppFn.constName? | return (← ppExpr e, precMax)
  let arg (k : Nat) : MetaM (Format × Prec) := printAt params args[args.size - k]!
  let isRelay (k : Nat) : Bool := args[args.size - k]!.isAppOf ``AC.Converter.relay
  let binop (s : String) (p : Prec) (l r : Format × Prec) : Format × Prec :=
    (paren p l ++ s ++ paren (p + 1) r, p)
  match c with
  | ``letFun => printAt params (args[3]!.beta #[args[2]!])
  | ``AC.Converter.id => return ("id", precMax)
  | ``ACLang.idle => return ("idle", precMax)
  | ``AC.Converter.relay => return ("relay", precMax)
  | ``AC.Converter.absorbR => arg 3
  | ``AC.Converter.comp =>
    if isRelay 2 then return ← arg 1
    if isRelay 1 then return ← arg 2
    if ← isDistinguisher args[args.size - 1]! then
      return (paren precAbsorb (← arg 1) ++ " ↩ " ++ paren precApp (← arg 2), precAbsorb)
    return binop " ; " precStack (← arg 2) (← arg 1)
  | ``AC.Converter.realWorld => return binop " ; " precStack (← arg 2) (← arg 1)
  | ``AC.Converter.par => return binop " ‖ " precPar (← arg 2) (← arg 1)
  | ``AC.Converter.parL | ``AC.Converter.act => return binop " ‖ " precPar (← arg 2) ("id", precMax)
  | ``AC.Converter.parR => return binop " ‖ " precPar ("id", precMax) (← arg 1)
  | ``AC.Converter.pair => return (Format.sbracket ((← arg 2).1 ++ ", " ++ (← arg 1).1), precMax)
  | ``AC.Converter.pow | ``AC.Converter.powS =>
    return (paren precMax (← arg 2) ++ " ^ " ++ (← ppExpr args.back!), precApp)
  | ``HAdd.hAdd => return binop " + " 65 (← arg 2) (← arg 1)
  | ``OfNat.ofNat => return (← ppExpr e, precMax)
  | _ => printConst params c e.getAppFn args

/-- A declaration applied to arguments: its explicit arguments, less the parameters. -/
partial def printConst (params : Array Expr) (c : Name) (fn : Expr) (args : Array Expr) :
    MetaM (Format × Prec) := do
  let info ← getFunInfoNArgs fn args.size
  let mut shown : Array Format := #[]
  for h : i in [0:args.size] do
    let a := args[i]
    unless (info.paramInfo[i]?.map (·.binderInfo.isExplicit)).getD true do continue
    if ← isType a then
      shown := shown.push (paren precMax (← ppExpr a, if a.getAppArgs.isEmpty then precMax else 0))
    else if !(a.isFVar && params.contains a) then
      shown := shown.push (paren precMax (← printAt params a))
  let name := format (c.eraseMacroScopes.replacePrefix `_root_ .anonymous)
  if shown.isEmpty then return (name, precMax)
  return (name ++ " " ++ Format.joinSep shown.toList " ", precApp)

end

/-- **A claim's simulator and errors** (`k xs sim εa εs`), under the claim's parameters `xs`: what
its statement `c.statement` says of them, whatever its kind (`Constructs`, `ConstructsAgainst`,
`AdvConstructs`, `UCAdaptiveConstructs`, each ending in the simulator and the two errors). -/
def withClaimParts {m : Type → Type} [Monad m] [MonadEnv m] [MonadControlT MetaM m] {α : Type}
    (c : Name) (k : Array Expr → Expr → Expr → Expr → m α) : m (Option α) := do
  let some v := ((← getEnv).find? (c ++ `statement)).bind (·.value?) | return none
  lambdaTelescope v fun xs body => do
    -- a pipeline claim's statement is what its proof concludes
    let q := if body.isAppOf ``ACLang.concl then body.getAppArgs[1]! else body
    let args := q.getAppArgs
    unless args.size ≥ 3 do return none
    some <$> k xs args[args.size - 3]! args[args.size - 2]! args[args.size - 1]!

/-- A claim's simulator and errors, printed. -/
def claimParts (c : Name) : MetaM (Option (Format × Format × Format)) :=
  withClaimParts c fun xs sim ea es => return ((← printAt xs sim).1, (← printAt xs ea).1, (← printAt xs es).1)

end ACLang.Elab
