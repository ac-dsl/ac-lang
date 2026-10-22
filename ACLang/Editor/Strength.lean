/-
# How strong a claim is

**`#strength c in M`** reads the claim's security error term by term (`ACLang.Target.Cost`) and
shows the bound it composes to in the cost model `M`, as a function of the budget `b` and the
claim's parameters:
- a sum is bounded by the sum of the bounds;
- an error at a distinguisher with `α` absorbed is bounded at `α`'s overhead, found among the
  theorems tagged **`@[overhead]`**;
- an assumption's error is bounded by a theorem tagged `@[discharges a]` that concludes
  `Strength M eps f`;
- `n` copies sum along their hybrid steps.

**What is missing is not a failure.** A bound or an overhead that nothing provides becomes an
*obligation*, named in the bound (`?t`, `?f`) and listed beneath it, and the bound holds under it.
`strength c in M` declares the theorem `c.strength`, with the obligations as hypotheses, as an
assumption is a hypothesis.

**`#strength c in M at n := 128, b := 2^64`** fixes parameters and the budget, and prints the bound
as a number and in bits. That figure is computed in floating point, for display only; the theorem
is the bound. Without `in M`, `#strength c` uses every cost model a discharge of the claim's
assumptions is stated in. Claim panels show the same, folded.
-/
import ACLang.Editor.Budget
import ACLang.Target.Cost.Basic

namespace ACLang.Elab

open Lean Elab Command Meta

/-! ## Overheads -/

/-- Every theorem tagged `@[overhead]`. -/
initialize overheadExt : Registry Unit ← mkRegistry id

/-- **`@[overhead]`**: the theorem says what absorbing a converter costs, `Overhead M α t`. -/
syntax (name := overhead) &"overhead" : attr

initialize registerBuiltinAttribute {
  name := `overhead
  descr := "a theorem saying what absorbing a converter into a distinguisher costs"
  add := fun decl _ _ => do
    unless (← getConstInfo decl).type.getForallBody.isAppOf ``ACLang.Overhead do
      throwError "`{decl}` does not conclude `Overhead M α t`"
    modifyEnv (overheadExt.addEntry · (decl, ()))
}

/-! ## Reading an error -/

/-- Synthesize the instance arguments not yet assigned. -/
def synthInsts (xs : Array Expr) (bis : Array BinderInfo) : MetaM Bool := do
  for x in xs, bi in bis do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
      let some i ← synthInstance? (← inferType x) | return false
      unless ← isDefEq x i do return false
  return true

/-- **Apply `thm` to `goal`**: its conclusion unified with `goal`, its instances synthesized. The
proof, and the hypotheses left: metavariables, for the caller to fill. -/
def applyThm (thm : Name) (goal : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let c ← mkConstWithFreshMVarLevels thm
  let (xs, bis, concl) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq concl goal do return none
  unless ← synthInsts xs bis do return none
  return some (mkAppN c xs, ← xs.filterM fun x => return !(← x.mvarId!.isAssigned))

/-- `thm` applied to `args`, its explicit arguments in order; the rest found by unification. Unlike
`mkAppM`, in the current metavariable context, so that what is owed may be assigned later. -/
def mkAppHere (thm : Name) (args : Array Expr) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels thm
  let (xs, bis, _) ← forallMetaTelescope (← inferType c)
  let explicit := (xs.zip bis).filter (·.2.isExplicit) |>.map (·.1)
  for x in explicit, a in args do
    unless ← isDefEq (← inferType x) (← inferType a) do
      throwError "`{thm}` does not apply to {a} : {← inferType a}"
    x.mvarId!.assign a
  unless ← synthInsts xs bis do throwError "`{thm}`: instances not found"
  instantiateMVars (mkAppN c xs)

/-- A cost model's budgets. -/
def budgetOf (M : Expr) : MetaM Expr := mkAppM ``ACLang.CostModel.Budget #[M]

/-- **Find an overhead**: a proof of `goal`, `Overhead M α ?t`, from the `@[overhead]` theorems,
chaining through their `Overhead` hypotheses; its other hypotheses are left, as side conditions. -/
partial def findOverhead (goal : Expr) (depth : Nat := 8) : MetaM (Option (Expr × Array Expr)) := do
  if depth == 0 then return none
  for (thm, _) in (overheadExt.getState (← getEnv)).toList do
    let r? ← commitWhenSome? do
      let some (p, hs) ← applyThm thm goal | return none
      let mut left := #[]
      for h in hs do
        let ty ← instantiateMVars (← inferType h)
        if ty.isAppOf ``ACLang.Overhead then
          let some (q, more) ← findOverhead ty (depth - 1) | return none
          unless ← isDefEq h q do return none
          left := left ++ more
        else if ← isProp ty then left := left.push h
      return some (p, left)
    if r?.isSome then return r?
  return none

/-- Obligations: what nothing provides, as metavariables. -/
abbrev WalkM := StateRefT (Array Expr) MetaM

/-- An obligation of type `ty`. -/
def obligation (ty : Expr) (n : Name) : WalkM Expr := do
  let m ← mkFreshExprMVar ty (userName := n)
  modify (·.push m)
  return m

/-- `Strength M ε ?f`, `?f` fresh. -/
def strengthGoal (M ε : Expr) (n : Name := `f) : MetaM Expr := do
  mkAppHere ``ACLang.Strength #[M, ε, ← mkFreshExprMVar (← mkArrow (← budgetOf M) (mkConst ``Real)) (userName := n)]

/-- An overhead of `α` in `M`, found or owed. -/
def overheadOf (M α : Expr) : WalkM Expr := do
  let B ← budgetOf M
  let goal ← mkAppHere ``ACLang.Overhead #[M, α, ← mkFreshExprMVar (← mkArrow B B) (userName := `t)]
  if let some (p, left) ← findOverhead goal then
    modify (· ++ left)
    return p
  obligation goal `overhead

/-- Is `e` the literal `0`? -/
def isZeroLit (e : Expr) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.rawNatLit? == some 0

/-- The innermost absorption into `D`: a subterm `α.comp D`. -/
def absorbedInto (D body : Expr) : Option Expr :=
  body.find? fun e => e.isAppOf ``AC.Converter.comp && e.appArg! == D

mutual

/-- **Fill a hypothesis** `h : Strength M ε ?f` or `h : ∀ n, Overhead M (α n) (?t n)`. -/
partial def fill (M h : Expr) : WalkM Unit := do
  let ty ← instantiateMVars (← inferType h)
  if ty.isAppOf ``ACLang.Strength then
    let p ← walk M ty.appFn!.appArg!
    unless ← isDefEq h p do modify (·.push h)
  else
    -- a family of overheads, one per number of copies
    let r? ← forallTelescope ty fun ns body => do
      unless body.isAppOf ``ACLang.Overhead do return none
      let some (p, left) ← findOverhead body | return none
      return some (← mkLambdaFVars ns p, left)
    match r? with
    | some (p, left) => if ← isDefEq h p then modify (· ++ left) else modify (·.push h)
    | none => modify (·.push h)

/-- **A proof of `Strength M ε f`**, for the `f` the error's terms compose to. -/
partial def walk (M ε : Expr) : WalkM Expr := do
  let ε ← instantiateMVars ε
  let .forallE _ dom _ _ ← whnfR (← inferType ε) | obligation (← strengthGoal M ε) `strength
  withLocalDeclD `D dom fun D => do
    let body := (mkApp ε D).headBeta
    let owe : WalkM Expr := do obligation (← strengthGoal M ε) `strength
    let lemma_ (thm : Name) (goal : Expr) : WalkM Expr := do
      let some (p, hs) ← applyThm thm goal | owe
      for h in hs do fill M h
      return p
    if body.isAppOfArity ``HAdd.hAdd 6 then
      let p₁ ← walk M (← mkLambdaFVars #[D] (body.getArg! 4))
      let p₂ ← walk M (← mkLambdaFVars #[D] (body.getArg! 5))
      return ← mkAppHere ``ACLang.strength_add #[p₁, p₂]
    unless body.containsFVar D.fvarId! do
      return ← lemma_ (if isZeroLit body then ``ACLang.strength_zero else ``ACLang.strength_const)
        (← strengthGoal M ε)
    if let some s := absorbedInto D body then
      -- `ε' (α.comp D)`: the rest, at the distinguisher with `α` absorbed
      let rest ← withLocalDeclD `D (← inferType s) fun Y => do
        let b := body.replace fun e => if e == s then some Y else none
        if b.containsFVar D.fvarId! then return none
        return some (← mkLambdaFVars #[Y] b)
      if let some ε' := rest then
        let p ← walk M ε'
        return ← mkAppHere ``ACLang.strength_absorb #[p, ← overheadOf M s.appFn!.appArg!]
    if body.appArg! == D && !body.appFn!.containsFVar D.fvarId! then
      let head := body.appFn!
      if head.isAppOf ``AC.powErrS then return ← lemma_ ``ACLang.strength_powErrS (← strengthGoal M head)
      -- an assumption's error: its discharges
      let goal ← strengthGoal M head
      for (thm, _) in (dischargeExt.getState (← getEnv)).toList do
        if let some p ← (commitWhenSome? (applyThm thm goal) : MetaM _) then
          modify (· ++ p.2)
          return p.1
      return ← obligation goal `bound
    owe

end

/-- A sum with its literal `0` terms dropped. -/
partial def dropZeros (e : Expr) : Expr :=
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let (a, b) := (dropZeros (e.getArg! 4), dropZeros (e.getArg! 5))
    if isZeroLit a then b else if isZeroLit b then a else mkAppN e.appFn!.appFn! #[a, b]
  else e

/-- **Name what is owed** by what it is owed for: `bound_eps : Strength M eps f_eps`,
`overhead_ρ : Overhead M ρ t_ρ`. -/
def nameOwed (owed : Array Expr) : MetaM Unit := do
  for o in owed do
    let ty ← instantiateMVars (← inferType o)
    let some (kind, fn) := if ty.isAppOf ``ACLang.Strength then some ("bound", "f")
      else if ty.isAppOf ``ACLang.Overhead then some ("overhead", "t") else none | continue
    let what := ty.getArg! (ty.getAppNumArgs - 2)
    let tag := match what.getAppFn.constName? with
      | some (.str _ s) => s
      | _ => "it"
    o.mvarId!.setUserName (.mkSimple s!"{kind}_{tag}")
    let f := ty.appArg!
    if f.isMVar then f.mvarId!.setUserName (.mkSimple s!"{fn}_{tag}")

/-- The bound a proof of `Strength M ε f` establishes: `f`, its redexes reduced. -/
def boundOf (p : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType p)
  Core.betaReduce ty.appArg!

/-! ## Numbers -/

/-- **A real number, in floating point**, for display: arithmetic, `log`, `exp`, `sqrt`, casts;
definitions are unfolded. -/
partial def evalFloat (e : Expr) : MetaM (Option Float) := do
  let e := (← instantiateMVars e).headBeta
  let bin (f : Float → Float → Float) : MetaM (Option Float) := do
    let some a ← evalFloat (e.getArg! 4) | return none
    let some b ← evalFloat (e.getArg! 5) | return none
    return some (f a b)
  match e.getAppFn.constName?, e.getAppNumArgs with
  | some ``HAdd.hAdd, 6 => bin (· + ·)
  | some ``HSub.hSub, 6 => bin (· - ·)
  | some ``HMul.hMul, 6 => bin (· * ·)
  | some ``HDiv.hDiv, 6 => bin (· / ·)
  | some ``HPow.hPow, 6 => bin Float.pow
  | some ``Neg.neg, 3 => return (← evalFloat (e.getArg! 2)).map (- ·)
  | some ``Inv.inv, 3 => return (← evalFloat (e.getArg! 2)).map (1 / ·)
  | some ``OfNat.ofNat, 3 => return (e.getArg! 1).rawNatLit?.map Nat.toFloat
  | some ``Nat.cast, 3 | some ``NatCast.natCast, 3 | some ``Int.cast, 3 => evalFloat (e.getArg! 2)
  | some `Real.log, 1 => return (← evalFloat (e.getArg! 0)).map Float.log
  | some `Real.exp, 1 => return (← evalFloat (e.getArg! 0)).map Float.exp
  | some `Real.sqrt, 1 => return (← evalFloat (e.getArg! 0)).map Float.sqrt
  | _, _ =>
    if let some n := e.rawNatLit? then return some n.toFloat
    if let some e' ← unfoldDefinition? e then return ← evalFloat e'
    let e' ← whnf e
    if e' != e then evalFloat e' else return none

/-- A bound, in bits. -/
def bitsOf (x : Float) : String :=
  if x ≤ 0 then "0: perfect"
  else if x ≥ 1 then s!"{x}: no security"
  else
    let k := -Float.log2 x
    s!"2^-{(k * 100).round / 100} ({k.floor.toUInt64} bits)"

/-! ## The report -/

/-- The cost models the claim's assumptions are bounded in: those of their `Strength` discharges. -/
def modelsOf (c : Name) : MetaM (Array Expr) := do
  let env ← getEnv
  let byEps := (assumptionExt.getState env).foldl (fun m a (e, _) => m.insert e a) ({} : NameMap Name)
  let some used ← withClaimParts c fun _ _ ea es =>
      return (es.getUsedConstants ++ ea.getUsedConstants).filterMap byEps.find?
    | return #[]
  let mut ms := #[]
  for (thm, a) in (dischargeExt.getState env).toList do
    unless used.contains a do continue
    let ty := (← getConstInfo thm).type.getForallBody
    unless ty.isAppOf ``ACLang.Strength && !ty.hasLooseBVars do continue
    let M := ty.getArg! (ty.getAppNumArgs - 4)
    unless ← ms.anyM (isDefEq · M) do ms := ms.push M
  return ms

/-- The model `C` an error is stated in. -/
def modelOfErr (ε : Expr) : MetaM Expr := do
  let .forallE _ D _ _ ← whnfR (← inferType ε) | throwError "not an error: {ε}"
  let P := (← whnfR D).getArg! 1
  return (← whnfR (← inferType P)).getArg! 0

/-- **The strength of `c`**, in `M` (or in every model its assumptions are bounded in): the bound,
what is owed, and — given values `at` for parameters and for the budget `b` — the bound as a number. -/
def strengthLines (c : Name) (M? : Option Term) (at_ : Array (Name × Term) := #[]) :
    TermElabM (Array String) := do
  let Ms : Array (Option Expr) ← if M?.isSome then pure #[none] else pure ((← modelsOf c).map some)
  if Ms.isEmpty then return #["  no cost model: no assumption of the claim has a bound `Strength M eps f`"]
  let r? ← withClaimParts c fun xs _ _ es => do
    -- an adaptive claim's error is one per honest set: read at a given one
    let ty ← whnfR (← inferType es)
    let adaptive ← match ty with
      | .forallE _ d _ _ => do pure !(← whnfR d).isAppOf ``AC.Converter
      | _ => pure false
    let go (ε : Expr) (sets : Array Expr) : TermElabM (Array String) := do
      let mut out := #[]
      for Mo in Ms do
        let M ← match Mo with
          | some M => pure M
          | none => do
            let C ← modelOfErr ε
            let τ ← mkAppOptM ``ACLang.CostModel #[C, none, none, none, none]
            let M ← Term.elabTermEnsuringType M?.get! τ
            Term.synthesizeSyntheticMVarsNoPostponing
            instantiateMVars M
        let (p, owed) ← (walk M ε).run #[]
        nameOwed owed
        let ok ← try check p; pure true catch _ => pure false
        let f ← boundOf p
        let names ← sets.mapM fun x => return toString (← x.fvarId!.getUserName).eraseMacroScopes
        let pre := if sets.isEmpty then "" else s!"{" ".intercalate names.toList} ↦ "
        let bound ← withLocalDeclD `b (← budgetOf M) fun b => do
          return s!"{pre}b ↦ {← ppExpr (dropZeros (← Core.betaReduce (f.beta #[b])))}"
        out := out ++ #[s!"  in {← ppExpr M}", s!"    bound   {bound}"]
        unless ok do out := out.push "    (the bound did not check: report this)"
        for o in owed do
          out := out.push s!"    owed    {← ppExpr o} : {← ppExpr (← instantiateMVars (← inferType o))}"
        unless at_.isEmpty do
          let mut v := f
          let mut fixed := #[]
          for (n, t) in at_ do
            if n == `b then
              v := v.beta #[← Term.elabTermEnsuringType t (← budgetOf M)]
            else if let some x ← xs.findM? fun x => return (← x.fvarId!.getUserName) == n then
              let e ← Term.elabTermEnsuringType t (← inferType x)
              v := v.replaceFVar x e
            else throwErrorAt t "`{n}` is neither the budget `b` nor a parameter of the claim"
            fixed := fixed.push s!"{n} = {← ppExpr (← Term.elabTerm t none)}"
          Term.synthesizeSyntheticMVarsNoPostponing
          let v' ← instantiateMVars v
          let num ← if v'.hasFVar || v'.hasExprMVar || v'.isLambda then pure none else evalFloat v'
          out := out.push s!"    at {", ".intercalate fixed.toList}: {match num with
            | some x => s!"ε ≤ {bitsOf x}, in floating point"
            | none => "not a number: fix the budget `b` and every parameter the bound depends on"}"
      return out
    if adaptive then
      let .forallE n d _ _ := ty | return #[]
      withLocalDeclD n d fun X => go (mkApp es X).headBeta #[X]
    else go es #[]
  return r?.getD #[]

/-! ## `#strength` and `strength` -/

/-- **`#strength c in M at x := v, …`**: how strong the claim `c` is in the cost model `M`. -/
syntax (name := strengthCmd) "#strength " ident (" in " term:max)?
  (" at " sepBy1(ident " := " term, ", "))? : command

@[command_elab strengthCmd] def elabStrength : CommandElab := fun stx => do
  let st ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (stx[1]!.getId ++ `statement))
  liftTermElabM <| addConstInfo stx[1]! st
  let M? := (optGroup stx[2]!).map fun g => (⟨g[1]!⟩ : Term)
  let at_ := ((optGroup stx[3]!).map fun g => g[1]!.getSepArgs.map fun a => (a[0]!.getId, (⟨a[2]!⟩ : Term))).getD #[]
  let ls ← liftTermElabM <| strengthLines st.getPrefix M? at_
  logInfo m!"{"\n".intercalate ((← relText s!"strength of {st.getPrefix}") :: (← ls.mapM relText).toList)}"

/-- **Abstract what is left**: every metavariable of `e`'s proof `p` and type, owed or not, becomes a
hypothesis, those that others' types mention first. -/
partial def withOwed {α : Type} (es : Array Expr) (k : Array Expr → TermElabM α) : TermElabM α := do
  let es ← es.mapM instantiateMVars
  let ms ← es.foldlM (fun acc e => return acc ++ (← getMVarsNoDelayed e)) #[]
  let ms := ms.foldl (fun acc m => if acc.contains m then acc else acc.push m) #[]
  -- one whose type mentions no other left
  let ready ← ms.findM? fun m => do
    let ty ← instantiateMVars (← m.getType)
    return !(← getMVarsNoDelayed ty).any (ms.contains ·)
  let some m := ready | k #[]
  let n := (← m.getDecl).userName.eraseMacroScopes
  withLocalDeclD (if n.isAnonymous then `h else n) (← instantiateMVars (← m.getType)) fun x => do
    m.assign x
    withOwed es fun xs => k (#[x] ++ xs)

/-- **Declare `c.strength`**: the claim's security error is within the bound in `M`, under what is
owed. -/
def declareStrength (c : Name) (Mstx : Term) : TermElabM Unit := do
  let some (ty, val) ← withClaimParts c fun xs _ _ es => do
      let tyE ← whnfR (← inferType es)
      let sets ← match tyE with
        | .forallE n d _ _ => do
          if (← whnfR d).isAppOf ``AC.Converter then pure none else pure (some (n, d))
        | _ => pure none
      let go (ε : Expr) (pre : Array Expr) : TermElabM (Expr × Expr) := do
        let τ ← mkAppOptM ``ACLang.CostModel #[← modelOfErr ε, none, none, none, none]
        let M ← Term.elabTermEnsuringType Mstx τ
        Term.synthesizeSyntheticMVarsNoPostponing
        let (p, owed) ← (walk (← instantiateMVars M) ε).run #[]
        nameOwed owed
        let t ← inferType p
        withOwed #[t, p] fun hs => do
          let all := xs ++ pre ++ hs
          return (← mkForallFVars all (← instantiateMVars t), ← mkLambdaFVars all (← instantiateMVars p))
      match sets with
      | some (n, d) => withLocalDeclD n d fun X => go (mkApp es X).headBeta #[X]
      | none => go es #[]
    | throwError "`{c}` is not a claim"
  let ty ← instantiateMVars ty
  let val ← instantiateMVars val
  if ty.hasMVar || val.hasMVar then throwError "the bound has unresolved parts: {ty}"
  let ls := (collectLevelParams {} ty).params.toList
  addDecl (.thmDecl { name := c ++ `strength, levelParams := ls, type := ty, value := val })

end ACLang.Elab

namespace AcSpec

open Lean Elab Command ACLang.Elab

def kwStrength : ParserDescr := .nonReservedSymbol "strength" true

/-- **`strength c in M`**: declare `c.strength`, the bound on the claim `c`'s security error in the
cost model `M`, with what nothing provides as hypotheses. -/
scoped syntax (name := acStrength) kwStrength ident " in " term : command

@[command_elab acStrength] def elabStrengthDecl : CommandElab := fun stx => do
  let st ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (stx[1]!.getId ++ `statement))
  liftTermElabM <| addConstInfo stx[1]! st
  liftTermElabM <| declareStrength st.getPrefix ⟨stx[3]!⟩

end AcSpec
