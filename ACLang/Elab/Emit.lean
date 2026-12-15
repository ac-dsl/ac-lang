/-
# Emitting generated code

What every elaborator uses: the file's model, emitting a generated command, referring to a generated
constant, the instance arguments a declaration needs, and the small builders of generated terms —
nesting to the right, injections into nested sums, relabellings proved port by port.
-/
import ACLang.Read
import ACLang.Target.Ports
import ACLang.Target.Scheme
import ACLang.Target.Pow.Basic
import ACLang.Target.Compose
import AC.Security.Adaptive

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- The model the file's specifications are written in (`model M`). -/
register_option acspec.model : String := {
  defValue := ""
  descr := "the model a specification is written in: a constant, or a variable in scope"
}

/-- The file's model, as a term. -/
def model : CommandElabM Term := do
  let m := acspec.model.get (← getOptions)
  if m.isEmpty then throwError "no model: say `model M` before the first specification"
  return mkIdent m.toName

/-- **Compile every declaration in the hybrid form**, as one holding quantum data is: classical ports become hybrid
ports with no quantum parts. A file whose claims mix classical and quantum declarations sets it, so that its worlds
have one form (one interface shape, `HRes`/`HConv` data) for hybrid fusion. -/
register_option acspec.hybrid : Bool := {
  defValue := false
  descr := "compile every declaration in the hybrid form, so that a file's worlds have one form"
}

/-- Print every generated command. -/
register_option acspec.debug : Bool := {
  defValue := false
  descr := "print the commands a specification generates"
}

/-- The resources declared so far that hold quantum data: their faces are hybrid. -/
initialize quantumExt : Registry Unit ← mkRegistry id

/-- Every command generated, by the declaration it defines: what `#generated` and a declaration's
panel show (`ACLang.Editor.Panel`). -/
initialize generatedExt : SimplePersistentEnvExtension (Name × Syntax) (Array (Name × Syntax)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := (·.foldl (· ++ ·) #[]) }

/-- The name a generated command declares, if it declares one. -/
partial def declaredName (stx : Syntax) : Option Name :=
  if stx.isOfKind ``Lean.Parser.Command.declId then some stx[0]!.getId.eraseMacroScopes
  else stx.getArgs.findSome? declaredName

/-- Syntax as a reader sees it: positions dropped, hygiene's macro scopes erased. -/
partial def forReading : Syntax → Syntax
  | .node _ k args => .node .none k (args.map forReading)
  | .atom _ v => .atom .none v
  | .ident _ _ n _ => mkIdent n.eraseMacroScopes
  | s => s

/-- For each generated constant, the section variables a reference must apply to it, explicit ones in
order: the leading binders of its type that are section variables and not its own parameters. Told at
emission, when both are known, and not guessed from names at the reference: a parameter named like a
section variable (`resource BOX (M : Type)` under a `scheme` with a type `M`) is not that variable. -/
initialize sectionArgsExt : Registry (Array Name) ← mkRegistry id

/-- The binders a declaration's signature writes, one entry per bound name; `none` for an anonymous
instance. -/
partial def ownBinders (stx : Syntax) : Option (Array (Option Name)) :=
  if stx.isOfKind ``Lean.Parser.Command.declSig || stx.isOfKind ``Lean.Parser.Command.optDeclSig then
    some <| stx[0]!.getArgs.foldl (init := #[]) fun acc b =>
      if b.isOfKind ``Lean.Parser.Term.instBinder then acc.push none
      else if b.isOfKind ``Lean.Parser.Term.explicitBinder || b.isOfKind ``Lean.Parser.Term.implicitBinder
          || b.isOfKind ``Lean.Parser.Term.strictImplicitBinder then
        acc ++ b[1]!.getArgs.map fun i => some i.getId.eraseMacroScopes
      else acc
  else stx.getArgs.findSome? ownBinders

/-- Which leading explicit arguments of `c` are section variables, given the binders its signature
wrote itself. -/
def sectionArgs (c : Name) (own : Array (Option Name)) : CommandElabM (Array Name) := do
  let secVars ← runTermElabM fun vars => vars.mapM fun v => v.fvarId!.getUserName
  let info ← getConstInfo c
  liftTermElabM <| Meta.forallTelescope info.type fun xs _ => do
    let decls ← xs.mapM (·.fvarId!.getDecl)
    let fits (p : Nat) : Bool := p + own.size ≤ decls.size && (own.size.all fun i _ =>
      match own[i]! with
      | some n => decls[p + i]!.userName.eraseMacroScopes == n
      | none => decls[p + i]!.binderInfo.isInstImplicit)
    -- the declaration's own binders come after the section variables: the last place they fit
    let start := if own.isEmpty then decls.size else
      ((List.range (decls.size + 1)).reverse.find? fits).getD 0
    let mut out := #[]
    for d in decls.extract 0 start do
      unless d.binderInfo.isExplicit do continue
      if own.isEmpty && !secVars.contains d.userName then break
      out := out.push d.userName
    return out

/-- Emit a generated command, recorded under the declaration it defines. -/
def emit (cmd : TSyntax `command) : CommandElabM Unit := do
  if acspec.debug.get (← getOptions) then logInfo m!"{cmd}"
  if let some n := declaredName cmd then
    modifyEnv (generatedExt.addEntry · ((← getCurrNamespace) ++ n, forReading cmd))
  elabCommand cmd
  if let some n := declaredName cmd then
    let c := (← getCurrNamespace) ++ n
    if (← getEnv).contains c then
      modifyEnv (sectionArgsExt.addEntry · (c, ← sectionArgs c ((ownBinders cmd).getD #[])))

/-- If `c` is polymorphic in its model (an implicit leading `{C : Type _}` followed by `[Category C]`),
return that binder's name so `refTo` can instantiate it with the current file's `model`. -/
def modelBinder? (c : Name) : CommandElabM (Option Name) := do
  let some info := (← getEnv).find? c | return none
  liftTermElabM <| Meta.forallBoundedTelescope info.type (some 2) fun xs _ => do
    if xs.size < 2 then return none
    let d0 ← xs[0]!.fvarId!.getDecl
    let d1 ← xs[1]!.fvarId!.getDecl
    if d0.binderInfo.isImplicit && d1.binderInfo.isInstImplicit &&
        d1.type.isAppOf ``CategoryTheory.Category then
      return some d0.userName
    return none

/-- A reference to a generated constant: applied to the section variables it took as explicit
arguments (Lean does not apply them for us), then to `args`. If `c` is model-polymorphic, its
implicit model parameter is pinned to the current file's `model`. -/
def refTo (c : Name) (args : Array Term := #[]) : CommandElabM Term := do
  let taken ← match (sectionArgsExt.getState (← getEnv)).find? c with
    | some taken => pure taken
    | none =>
      -- not emitted by the language (or before it recorded this): by name, as the leading binders
      let secVars ← runTermElabM fun vars => vars.mapM fun v => v.fvarId!.getUserName
      let info ← getConstInfo c
      liftTermElabM <| Meta.forallTelescope info.type fun xs _ => do
        let mut out := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          unless d.binderInfo.isExplicit do continue
          if secVars.contains d.userName then out := out.push d.userName else break
        return out
  match ← modelBinder? c with
  | some n => `($(mkIdent (`_root_ ++ c)) ($(mkIdent n) := $(← model)) $(taken.map (mkIdent ·))* $args*)
  | none => `($(mkIdent (`_root_ ++ c)) $(taken.map (mkIdent ·))* $args*)

/-- The type of a payload or an answer: `Unit` when there is none. -/
def payloadType (t : Option Term) : CommandElabM Term := do
  match t with | some t => pure t | none => `(Unit)

/-! ## Instance arguments, read off the declaration -/

/-- The names an explicit binder binds. -/
def binderNames (bs : Array Syntax) : Array Name :=
  bs.foldl (init := #[]) fun acc b =>
    if b.isOfKind ``explicitBinder then acc ++ b[1]!.getArgs.map (·.getId) else acc

/-- Does the term mention one of the names? -/
def mentions (ns : Array Name) (t : Syntax) : Bool :=
  (collectKind identKind t).any (ns.contains ·.getId) || (t.isIdent && ns.contains t.getId)

/-- Can the instance be found where the declaration is made, its parameters in scope? -/
def synthesizable (params : Array Syntax) (inst : Term) : CommandElabM Bool :=
  runTermElabM fun _ => do
    Term.elabBinders params fun _ => do
      let ty ← Term.elabType inst
      Term.synthesizeSyntheticMVarsNoPostponing
      return (← observing? (Meta.synthInstance ty)).isSome

/-- The instance arguments a declaration needs: `CanHold M τ` for each type it holds whose instance
the model does not already give, `Fintype`/`Nonempty` for a parameter it draws, `DecidableEq` for a
parameter used as a key. -/
def instBinders (M : Term) (params : Array Syntax) (held : Array Term) (body : Syntax) :
    CommandElabM (Array (TSyntax ``bracketedBinder)) := do
  let names := binderNames params
  let mut out : Array (TSyntax ``bracketedBinder) := #[]
  let mut done : Array Syntax := #[]
  -- an instance already among the parameters is not asked for again
  let given (t : Term) : Bool := params.any fun b => b.isOfKind ``instBinder && synEq b[2]! t
  for x in names do
    let id := mkIdent x
    let keyed := (collectKind ``app body).any fun a =>
      a[0]!.getId == `Map && (a[1]!.getArgs[0]?.any (·.getId == x))
    let listed := (collectKind ``app body).any fun a =>
      a[0]!.getId == `List && (a[1]!.getArgs[0]?.any (·.getId == x))
    let tested := [``AcSpec.inStx, ``AcSpec.notInStx, ``AcSpec.inParenStx, ``AcSpec.notInParenStx].any
      fun k => !(collectKind k body).isEmpty
    if (keyed || (tested && listed)) && !given (← `(DecidableEq $id)) then
      out := out.push (← `(bracketedBinderF| [DecidableEq $id]))
    if (collectKind ``AcSpec.uniformStx body).any (·[1]!.getId == x) then
      for inst in [← `(Fintype $id), ← `(Nonempty $id)] do
        unless given inst do out := out.push (← `(bracketedBinderF| [$inst:term]))
  for τ in held do
    if done.any (synEq · τ) then continue
    done := done.push τ
    let inst ← `(ACLang.CanHold $M $τ)
    unless ← synthesizable (params ++ out.map (·.raw)) inst do
      out := out.push (← `(bracketedBinderF| [$inst:term]))
  return out

/-- `I₁.sum (I₂.sum …)`: faces side by side, at the classical level. -/
def sumFaces (fs : Array Term) : CommandElabM Term := do
  let M ← model
  nestR fs (fun a b => `(ACLang.CIface.sum $a $b)) (← `(ACLang.CIface.empty (C := $M)))

/-- The term `Sum.inl`/`Sum.inr` nesting `t` as the `k`-th of `n` parts. -/
def injTerm (n k : Nat) (t : Term) : CommandElabM Term := do
  if n ≤ 1 then return t
  if k == 0 then `(Sum.inl $t) else `(Sum.inr $(← injTerm (n - 1) (k - 1) t))

/-- Substitute names in a term. -/
partial def substNames (m : List (Name × Syntax)) : Syntax → Syntax
  | s@(.ident _ _ n _) => (m.lookup n).getD s
  | .node info k args => .node info k (args.map (substNames m))
  | s => s

/-- Interfaces of the core side by side, nested to the right: `P₁ ⊕ᵢ (P₂ ⊕ᵢ …)`. -/
def sumI (xs : Array Term) : CommandElabM Term := do nestR xs (fun a b => `($a ⊕ᵢ $b)) (← `(()))

/-- Converters side by side, nested to the right. -/
def parI (xs : Array Term) : CommandElabM Term := do
  nestR xs (fun a b => `(AC.Converter.par $a $b)) (← `(()))

/-- Labels side by side, nested to the right. -/
def elimI (xs : Array Term) : CommandElabM Term := do nestR xs (fun a b => `(Sum.elim $a $b)) (← `(()))

/-- A relabelling that is the identity on ports, between interfaces with the same ports. -/
def relabelId (P Q : Term) : CommandElabM Term :=
  `(({ f := id, hIn := by ports_rfl, hOut := by ports_rfl } : AC.Relabel $P $Q))

/-- A relabelling, from the alternatives of its `f`. -/
def relabelFn (P Q : Term) (fs : Array (TSyntax ``matchAlt)) : CommandElabM Term :=
  `(({ f := fun $fs:matchAlt*, hIn := by ports_rfl, hOut := by ports_rfl } : AC.Relabel $P $Q))

/-- A relabelling, from where each port goes: `none` at a port that does not exist. -/
def relabelOf (P Q : Term) (pats : Array (Term × Option Term)) (x : Ident) : CommandElabM Term := do
  relabelFn P Q (← pats.mapM fun (q, v) => match v with
    | some v => `(matchAltExpr| | $q => $v)
    | none => `(matchAltExpr| | $q => nomatch $x))

/-- Converters stacked between two relays: `relay ρ ; c ; relay ρ'`. -/
def between (ρ c ρ' : Term) : CommandElabM Term :=
  `(AC.Converter.comp (AC.Converter.relay $ρ) (AC.Converter.comp $c (AC.Converter.relay $ρ')))

/-! ## Layouts

Where a regrouping moves ports, it moves whole parts — a face, a corruption port — between two
nestings of the same parts. So it is given by the two nestings. -/

/-- **A layout of an interface's ports**: named parts — all of an interface's ports, or the one port
`pat` — side by side, nested as `⊕ᵢ` nests them; or ports of one type (`alt`, as `Fin n` has). -/
inductive Lay where
  | part (key : Name) (pat : Option Term := none)
  | sum (parts : Array Lay)
  | alt (ports : Array Lay)
deriving Inhabited

/-- The part `k i`. -/
def Lay.idx (k : Name) (i : Nat) : Lay := .part (.mkNum k i)

/-- Each part's ports, as a pattern in `x`; a part with no ports is unnamed. -/
partial def Lay.ports (x : Ident) : Lay → CommandElabM (Array (Name × Term))
  | .part k p => return #[(k, p.getD x)]
  | .alt #[] | .sum #[] => return #[(.anonymous, x)]
  | .alt ps => return (← ps.mapM (·.ports x)).flatten
  | .sum ps => do
    let mut out := #[]
    for h : i in [0:ps.size] do
      for (k, p) in ← ps[i].ports x do out := out.push (k, ← injTerm ps.size i p)
    return out

/-- **The relabelling between two layouts**, from `P`'s ports laid out as `src` to `Q`'s laid out as
`dst`: each part of `Q` is the part of `P` of the same name. -/
def Lay.relabel (P Q : Term) (src dst : Lay) (x : Ident) : CommandElabM Term := do
  let from_ := (← src.ports x).filter (!·.1.isAnonymous)
  relabelOf P Q ((← dst.ports x).map fun (k, q) => (q, (from_.find? (·.1 == k)).map (·.2))) x

end ACLang.Elab
