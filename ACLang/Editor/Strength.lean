/-
# How strong a claim is

**A claim's strength is the claim against the distinguishers within a budget**: in the cost model
`M`, for every budget `b`,

    c.strength : ∀ b, AC.ConstructsAgainst (M.cls b) (M.cls b) R π F βR βF σ (fun _ => fa b) (fun _ => fs b)

— an ac-core statement, against the core's classes of distinguishers (`M.cls b`), within the bounds
`fa`, `fs` its two errors compose to; an adaptive claim's is an `AC.AdvConstructsAgainst`. There is
no other notion of security: **every theorem ac-lang declares is checked to conclude one of the
core's statements** (`checkSecurity`).

The bounds are read off the errors term by term (`ACLang.Target.Cost`):
- a sum is bounded by the sum of the bounds;
- an error at a distinguisher with `α` absorbed is bounded at `α`'s overhead, found among the
  theorems tagged **`@[overhead]`**;
- an assumption's error is bounded by a theorem tagged `@[discharges a]`, itself a security
  statement: `∀ b, AC.Secure (M.cls b) X id Y id (fun _ => f b)`, or against every distinguisher;
- `n` copies sum along their hybrid steps.

**`#strength c in M`** shows the two bounds as functions of the budget `b` and the claim's
parameters. **What is missing is not a failure.** A bound or an overhead that nothing provides
becomes an *obligation*, named in the bound (`?t`, `?f`) and listed beneath it. **`strength c in M`**
declares `c.strength`, with the obligations as hypotheses, as an assumption is a hypothesis; the
claim is one too when no proof of it, free of `sorry`, is in scope.

**`#strength c in M at n := 128, b := 2^64`** fixes parameters and the budget, and prints the bounds
as numbers and in bits. That figure is computed in floating point, for display only; the theorem
is the bound. `at` also fixes a constant, every application of it (`Fintype.card := 2 ^ 256`). A
quantity with an estimate declared by **`@[conjecture f] def est`** — the best attack known, where
`f` is the best advantage of an explicit reduction — is evaluated by its estimate, and the figure
says so: an estimate never enters a theorem. Without `in M`, `#strength c` uses every cost model a discharge of the claim's
assumptions is stated in. Claim panels show the same, folded. A `uc` claim fixes its classes in the
core, and has no strength here.
-/
import ACLang.Editor.Budget
import ACLang.Target.Cost.Basic
import ACLang.Target.Cost.Queries

namespace ACLang.Elab

open Lean Elab Command Meta

/-! ## Overheads -/

/-- Every theorem tagged `@[overhead]`. -/
initialize overheadExt : Registry Unit ← mkRegistry id

/-- **`@[overhead]`**: a fact the strength search may use — what absorbing a converter costs
(`Overhead M α t`), or what a cost model needs to know of a converter (`α.AsksPer k`). -/
syntax (name := overhead) &"overhead" : attr

initialize registerBuiltinAttribute {
  name := `overhead
  descr := "a fact about what converters cost, for #strength"
  add := fun decl _ _ => do
    unless ← Meta.MetaM.run' (Meta.isProp (← getConstInfo decl).type) do
      throwError "`{decl}` is not a theorem"
    modifyEnv (overheadExt.addEntry · (decl, ()))
}

/-! ## Conjectures: estimates, for display only -/

/-- Every estimate tagged `@[conjecture f]`, with the quantity `f` it estimates. -/
initialize conjectureExt : Registry Name ← mkRegistry id

/-- **`@[conjecture f]`** on `def est : … → ℝ`: `est` estimates the quantity `f`, of the same type
— typically how well the best attack known does with the resources of a budget, where `f` is the
best advantage of an explicit reduction within it. `#strength … at` evaluates a bound mentioning `f`
with `est` in its place, and says so. **Display only**: an estimate is a function, never a `Prop`,
and enters no theorem; `c.strength` keeps `f`. -/
syntax (name := conjecture) &"conjecture " ident : attr

initialize registerBuiltinAttribute {
  name := `conjecture
  descr := "an estimate of a quantity in a bound, for #strength's display; never in a theorem"
  add := fun decl stx _ => do
    let f ← realizeGlobalConstNoOverloadWithInfo stx[1]
    let ci ← getConstInfo decl
    unless ci matches .defnInfo _ do throwError "`{decl}` is not a definition: an estimate is a function"
    Meta.MetaM.run' do
      unless ← Meta.forallTelescopeReducing ci.type fun _ r => Meta.isDefEq r (mkConst ``Real) do
        throwError "`{decl}` is not a function into `ℝ`"
      unless ← Meta.isDefEq ci.type (← getConstInfo f).type do
        throwError "`{decl}` and `{f}` do not have the same type"
    modifyEnv (conjectureExt.addEntry · (decl, f))
}

/-! ## Certificates: what classical code asks -/

/-- How often `c` occurs in `e`. -/
partial def occurrences (c : Name) : Expr → Nat
  | .const n _ => if n == c then 1 else 0
  | .app f a => occurrences c f + occurrences c a
  | .lam _ t b _ | .forallE _ t b _ => occurrences c t + occurrences c b
  | .letE _ t v b _ => occurrences c t + occurrences c v + occurrences c b
  | .mdata _ e | .proj _ _ e => occurrences c e
  | _ => 0

/-- **How many questions a handler asks at most**, read off its term: each `Eff.query` once, the
alternatives of its `match` apart. `none` when it loops. -/
def queriesIn (h : Expr) : MetaM (Option Nat) := do
  if [``List.forM, ``ForIn.forIn, ``ForM.forM].any (occurrences · h > 0) then return none
  lambdaTelescope h fun _ body => do
    let body := body.headBeta
    let count := occurrences ``ACLang.Eff.query
    let some f := body.getAppFn.constName? | return some (count body)
    let some info := getMatcherInfoCore? (← getEnv) f | return some (count body)
    let start := info.numParams + 1 + info.numDiscrs
    return some ((body.getAppArgs.extract start (start + info.numAlts)).foldl (fun m a => max m (count a)) 0)

/-- Whether each generated classical converter is certified for the queries cost model. -/
register_option acspec.certify : Bool := {
  defValue := true
  descr := "certify what each generated classical converter asks, for the queries cost model"
}

/-- **A proof that the handler `h` asks at most `k` questions** (`h.AsksPer k`), from its code:
through each port, each answer received, each branch, by `simp`. `H`, when `h` is a sealed
handler's name applied, is unfolded first. -/
def proveCodeAsks (h : Expr) (k : Nat) (H : Option Name := none) : TermElabM (Option Expr) := do
  let goal ← mkAppM ``ACLang.CIface.Handler.AsksPer #[h, mkNatLit k]
  let mv ← mkFreshExprMVar goal
  let unfoldH : Array (TSyntax `tactic) ← match H with
    | some H => pure #[← `(tactic| unfold $(mkIdent H):ident)]
    | none => pure #[]
  let tacs : Array (TSyntax `tactic) := #[← `(tactic| unfold ACLang.CIface.Handler.AsksPer),
      ← `(tactic| intro j q v)] ++ unfoldH ++
    #[← `(tactic| repeat' (first | (intro _) | split | simp))]
  try
    let gs ← Term.withoutErrToSorry <| Tactic.run mv.mvarId! (tacs.forM Tactic.evalTactic)
    unless gs.isEmpty do return none
  catch _ => return none
  let code ← instantiateMVars mv
  if code.hasMVar || code.hasSyntheticSorry then return none
  return some code

/-- **Certify what a classical converter asks**: `N.askCode : h.AsksPer k` for its handler's code,
and `N.asks : N.AsksPer k` from it, `k` read off the handler, both tagged
`@[overhead]`. The first is what a model's cost model reads a generated converter by (ac-classical's
VCVio presentations); the second is the queries model's. Nothing is declared if the proof does not
go through. -/
def certifyAsks (N : Name) : TermElabM Unit := do
  unless acspec.certify.get (← getOptions) do return
  let ci ← getConstInfo N
  let some v := ci.value? | return
  let ok ← forallTelescope ci.type fun xs _ => do
    let body := (v.beta xs).headBeta
    unless body.isAppOf ``ACLang.CIface.Handler.conv do return none
    let h := body.appArg!
    let some H := h.getAppFn.constName? | return none
    let some hv := (← getConstInfo H).value? | return none
    let some k ← queriesIn hv | return none
    let codeGoal ← mkAppM ``ACLang.CIface.Handler.AsksPer #[h, mkNatLit k]
    let some code ← proveCodeAsks h k H | return none
    -- the converter: `N.AsksPer k`, by `conv_asksPer`
    let lhs := mkAppN (← mkConstWithLevelParams N) xs
    let goal ← mkAppM ``AC.Converter.AsksPer #[lhs, mkNatLit k]
    let val ← mkAppM ``ACLang.CIface.Handler.conv_asksPer #[body.appFn!.appArg!, h, code]
    return some (← mkForallFVars xs codeGoal, ← mkLambdaFVars xs code,
      ← mkForallFVars xs goal, ← mkLambdaFVars xs val)
  let some (ctype, cvalue, type, value) := ok | return
  addDecl (.thmDecl
    { name := N ++ `askCode, levelParams := ci.levelParams, type := ctype, value := cvalue })
  addDecl (.thmDecl { name := N ++ `asks, levelParams := ci.levelParams, type, value })
  modifyEnv (overheadExt.addEntry · (N ++ `askCode, ()))
  modifyEnv (overheadExt.addEntry · (N ++ `asks, ()))

/-! ## The one notion of security -/

/-- **The core's security statements.** Every theorem ac-lang declares concludes one of them. -/
def securityConsts : List Name :=
  [``AC.Secure, ``AC.Available, ``AC.ConstructsAgainst, ``AC.Constructs, ``AC.AdvConstructsAgainst,
   ``AC.AdvConstructs, ``AC.UCAdaptiveConstructs]

/-- What `e` concludes after its binders, through the definitions it is stated with: one of
`securityConsts`, or `none`. -/
partial def securityHead? (e : Expr) : MetaM (Option Name) := do
  forallTelescope (← whnfR e) fun _ b => do
    let some n := b.getAppFn.constName? | return none
    if securityConsts.contains n then return some n
    let some b' ← withTransparency .all (unfoldDefinition? b) | return none
    securityHead? b'.headBeta

/-- **The guard**: the declaration `n` — a theorem, or a statement — concludes one of the core's
security statements. ac-lang states security no other way, so anything else is an internal error. -/
def checkSecurity (n : Name) : MetaM Unit := do
  let ci ← getConstInfo n
  let ty ← if ci.isThm then pure ci.type else
    forallTelescope ci.type fun xs _ => do mkForallFVars xs (mkAppN (← mkConstWithLevelParams n) xs)
  if (← securityHead? ty).isNone then
    throwError "internal error: `{n}` is not one of the core's security statements \
      ({", ".intercalate (securityConsts.map (s!"`{·}`"))}), and ac-lang states security no other way"

/-! ## Reading an error -/

/-- Synthesize the instance arguments not yet assigned. -/
def synthInsts (xs : Array Expr) (bis : Array BinderInfo) : MetaM Bool := do
  for x in xs, bi in bis do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
      let some i ← synthInstance? (← inferType x) | return false
      unless ← isDefEq x i do return false
  return true

/-- The first instance argument that cannot be found. -/
def missingInst (xs : Array Expr) (bis : Array BinderInfo) : MetaM (Option Expr) := do
  for x in xs, bi in bis do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
      match ← synthInstance? (← inferType x) with
      | some i => unless ← isDefEq x i do return some (← instantiateMVars (← inferType x))
      | none => return some (← instantiateMVars (← inferType x))
  return none

/-- What applying a theorem to a goal came to. -/
inductive Applied where
  /-- Its proof, and the hypotheses left: metavariables, for the caller to fill. -/
  | ok (proof : Expr) (left : Array Expr)
  /-- Its conclusion is not the goal. -/
  | noMatch
  /-- Its conclusion is the goal, but this instance cannot be found where the goal is. -/
  | noInstance (ty : Expr)

/-- **Apply `thm` to `goal`**: its conclusion unified with `goal`, its instances synthesized; what is
left is hypotheses, or `thm` does not apply and the result says why. -/
def applyThmWhy (thm : Name) (goal : Expr) : MetaM Applied := do
  let c ← mkConstWithFreshMVarLevels thm
  let (xs, bis, concl) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq concl goal do return .noMatch
  if let some ty ← missingInst xs bis then return .noInstance ty
  return .ok (mkAppN c xs) (← xs.filterM fun x => return !(← x.mvarId!.isAssigned))

/-- **Apply `thm` to `goal`**: the proof, and the hypotheses left, for the caller to fill. -/
def applyThm (thm : Name) (goal : Expr) : MetaM (Option (Expr × Array Expr)) := do
  match ← applyThmWhy thm goal with
  | .ok p left => return some (p, left)
  | _ => return none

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

/-- **Find a fact**: a proof of `goal` — `Overhead M α ?t`, `α.AsksPer ?k`, … — from the
`@[overhead]` theorems, chaining through their hypotheses; what nothing proves is left, as an
obligation. A converter no theorem is about is read through its definition, down to what one is
about: a protocol, to its parties' converters. -/
partial def findFact (goal : Expr) (depth : Nat := 16) : MetaM (Option (Expr × Array Expr)) := do
  if depth == 0 then return none
  -- the code of a handler with no certificate (one written inline, a lambda): proved from its code
  if goal.isAppOf ``ACLang.CIface.Handler.AsksPer then
    let h := goal.appFn!.appArg!.headBeta
    if h.isLambda then
      if let some k ← queriesIn h then
        let k' := goal.appArg!
        if ← isDefEq k' (mkNatLit k) then
          if let some p ← (proveCodeAsks h k).run' then return some (p, #[])
  -- facts about the goal's converter as written come first: `par` unfolds to a stack, whose fact would
  -- charge more than the one about `par`
  let goalArgs := goal.getAppArgs
  let goalHead := if goalArgs.size < 2 then none else goalArgs[goalArgs.size - 2]!.getAppFn.constName?
  let thms := (overheadExt.getState (← getEnv)).toList
  let aboutHead ← thms.filterM fun (thm, _) => do
    let some info := (← getEnv).find? thm | return false
    forallTelescope info.type fun _ concl => do
      let args := concl.getAppArgs
      return goalHead.isSome && args.size ≥ 2 && args[args.size - 2]!.getAppFn.constName? == goalHead
  for (thm, _) in aboutHead ++ thms.filter (fun x => !aboutHead.contains x) do
    let r? ← commitWhenSome? do
      let some (p, hs) ← applyThm thm goal | return none
      let mut left := #[]
      for h in hs do
        let ty ← instantiateMVars (← inferType h)
        unless ← isProp ty do continue
        match ← findFact ty (depth - 1) with
        | some (q, more) => if ← isDefEq h q then left := left ++ more else left := left.push h
        | none => left := left.push h
      return some (p, left)
    if r?.isSome then return r?
  -- through the converter's definition; for what it asks, not into classical code: that is what
  -- certificates are for. A model's facts about classical code (ac-classical's) do apply there.
  let args := goal.getAppArgs
  if args.size < 2 then return none
  let α := args[args.size - 2]!
  let some α' ← withTransparency .all (unfoldDefinition? α) | return none
  if α'.getAppFn.isConstOf ``ACLang.CIface.Handler.conv && goal.isAppOf ``AC.Converter.AsksPer then
    return none
  let some (q, more) ← findFact (mkAppN goal.getAppFn (args.set! (args.size - 2) α')) (depth - 1)
    | return none
  -- a proof about the definition's body is one about the definition, sealed or not
  return some (← mkExpectedTypeHint q goal, more)

/-- What a walk found: obligations, what nothing provides, as metavariables; and notes, why a
candidate was set aside (a discharge that needs an instance the claim does not have). -/
structure Walk where
  /-- What is owed. -/
  owed : Array Expr := #[]
  /-- Why something that could have provided it did not. -/
  notes : Array String := #[]

/-- A walk over an error: what it finds accumulates in `Walk`. -/
abbrev WalkM := StateRefT Walk MetaM

/-- More is owed. -/
def addOwed (es : Array Expr) : WalkM Unit := modify fun s => { s with owed := s.owed ++ es }

/-- An obligation of type `ty`. -/
def obligation (ty : Expr) (n : Name) : WalkM Expr := do
  let m ← mkFreshExprMVar ty (userName := n)
  addOwed #[m]
  return m

/-- `ErrBound M ε ?f`, `?f` fresh. -/
def boundGoal (M ε : Expr) (n : Name := `f) : MetaM Expr := do
  mkAppHere ``ACLang.ErrBound #[M, ε, ← mkFreshExprMVar (← mkArrow (← budgetOf M) (mkConst ``Real)) (userName := n)]

/-- An overhead of `α` in `M`, found or owed. -/
def overheadOf (M α : Expr) : WalkM Expr := do
  let B ← budgetOf M
  let goal ← mkAppHere ``ACLang.Overhead #[M, α, ← mkFreshExprMVar (← mkArrow B B) (userName := `t)]
  if let some (p, left) ← findFact goal then
    addOwed left
    return p
  obligation goal `overhead

/-- Is `e` the literal `0`? -/
def isZeroLit (e : Expr) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.rawNatLit? == some 0

/-- The innermost absorption into `D`: a subterm `α.comp D`. -/
def absorbedInto (D body : Expr) : Option Expr :=
  body.find? fun e => e.isApp && e.isAppOf ``AC.Converter.comp && e.appArg! == D

/-- **An assumption's bound, from its discharges**: `goal` is `ErrBound M (eps …) ?f`, proved from a
discharge `∀ b, Secure (M.cls b) X id Y id (fun _ => f b)` — those stated in `M` first — or from one
against every distinguisher. The proof, and what the discharge assumes. A discharge that has the right
conclusion but cannot be used, because the claim does not provide an instance it needs or because it
leaves a type or an instance undetermined, is set aside with a note saying why: the bound is then owed,
and the report does not leave the reader wondering why a discharge in scope was not used. -/
def discharged (goal head : Expr) : WalkM (Option (Expr × Array Expr)) := do
  let some eps := head.getAppFn.constName? | return none
  let env ← getEnv
  let some (a, _) := (assumptionExt.getState env).toList.find? (·.2.1 == eps) | return none
  let thms := (dischargeExt.getState env).toList.filterMap fun (t, a') => if a' == a then some t else none
  for lem in [``ACLang.errBound_of_secure, ``ACLang.errBound_of_secure_univ] do
    for thm in thms do
      let why ← IO.mkRef (none : Option String)
      let r? ← (commitWhenSome? do
        -- `eps` is the distance between its resources: seen through its definition
        let some (p, hs) ← withTransparency .all (applyThm lem goal) | return none
        let some h := hs.back? | return none
        let some (q, left) ← forallTelescope (← instantiateMVars (← inferType h)) fun bs body => do
            match ← applyThmWhy thm body with
            | .noMatch => return none
            | .noInstance ty =>
              why.set (some s!"the claim provides no instance `{← ppExpr ty}`")
              return none
            | .ok q left =>
              -- what is left must be a hypothesis; a type or an instance left open is not owed, it is
              -- undetermined, and a figure built on it would silently be "not a number"
              for x in left do
                let ty ← instantiateMVars (← inferType x)
                unless ← isProp ty do
                  why.set (some s!"it leaves `{← ppExpr ty}` undetermined")
                  return none
              return some (← mkLambdaFVars bs q, left)
          | return none
        unless ← isDefEq h q do return none
        return some (← mkExpectedTypeHint p goal, left) : MetaM (Option (Expr × Array Expr)))
      if r?.isSome then return r?
      if let some w ← why.get then
        modify fun s => { s with notes := s.notes.push s!"discharge {thm} not used: {w}" }
  return none

mutual

/-- **Fill a hypothesis** `h : ErrBound M ε ?f` or `h : ∀ n, Overhead M (α n) (?t n)`. -/
partial def fill (M h : Expr) : WalkM Unit := do
  let ty ← instantiateMVars (← inferType h)
  if ty.isAppOf ``ACLang.ErrBound then
    let p ← walk M ty.appFn!.appArg!
    unless ← isDefEq h p do addOwed #[h]
  else
    -- a family of overheads, one per number of copies
    let r? ← forallTelescope ty fun ns body => do
      unless body.isAppOf ``ACLang.Overhead do return none
      let some (p, left) ← findFact body | return none
      return some (← mkLambdaFVars ns p, left)
    match r? with
    | some (p, left) => if ← isDefEq h p then addOwed left else addOwed #[h]
    | none => addOwed #[h]

/-- **A proof of `ErrBound M ε f`**, for the `f` the error's terms compose to. -/
partial def walk (M ε : Expr) : WalkM Expr := do
  let ε ← instantiateMVars ε
  let .forallE _ dom _ _ ← whnfR (← inferType ε) | obligation (← boundGoal M ε) `bound
  withLocalDeclD `D dom fun D => do
    let body := (mkApp ε D).headBeta
    let owe : WalkM Expr := do obligation (← boundGoal M ε) `bound
    let lemma_ (thm : Name) (goal : Expr) : WalkM Expr := do
      let some (p, hs) ← applyThm thm goal | owe
      for h in hs do fill M h
      return p
    if body.isAppOfArity ``HAdd.hAdd 6 then
      let p₁ ← walk M (← mkLambdaFVars #[D] (body.getArg! 4))
      let p₂ ← walk M (← mkLambdaFVars #[D] (body.getArg! 5))
      return ← mkAppHere ``ACLang.errBound_add #[p₁, p₂]
    unless body.containsFVar D.fvarId! do
      return ← lemma_ (if isZeroLit body then ``ACLang.errBound_zero else ``ACLang.errBound_const)
        (← boundGoal M ε)
    if let some s := absorbedInto D body then
      -- `ε' (α.comp D)`: the rest, at the distinguisher with `α` absorbed
      let rest ← withLocalDeclD `D (← inferType s) fun Y => do
        let b := body.replace fun e => if e == s then some Y else none
        if b.containsFVar D.fvarId! then return none
        return some (← mkLambdaFVars #[Y] b)
      if let some ε' := rest then
        let p ← walk M ε'
        return ← mkAppHere ``ACLang.errBound_absorb #[p, ← overheadOf M s.appFn!.appArg!]
    if body.appArg! == D && !body.appFn!.containsFVar D.fvarId! then
      let head := body.appFn!
      if head.isAppOf ``AC.powErrS then return ← lemma_ ``ACLang.errBound_powErrS (← boundGoal M head)
      -- an assumption's error: its discharges
      let goal ← boundGoal M head
      if let some (p, left) ← discharged goal head then
        addOwed left
        return p
      return ← obligation goal `bound
    owe

end

/-- A bound, tidied for reading: closed counts computed, and `0 + x`, `x * 1` and the like reduced. -/
def tidy (e : Expr) : MetaM Expr := do
  let e ← Core.betaReduce (← instantiateMVars e)
  Meta.transform e (post := fun e => do
    if !e.hasFVar && !e.hasMVar && !e.isRawNatLit && (← isDefEq (← inferType e) (mkConst ``Nat)) then
      if let some n := (← whnf e).rawNatLit? then return .done (mkNatLit n)
    let isLit (k : Nat) (x : Expr) := isZeroLit x && k == 0 ||
      (x.isAppOfArity ``OfNat.ofNat 3 && x.appFn!.appArg!.rawNatLit? == some k) || x.rawNatLit? == some k
    if e.isAppOfArity ``HAdd.hAdd 6 then
      if isLit 0 (e.getArg! 4) then return .done (e.getArg! 5)
      if isLit 0 (e.getArg! 5) then return .done (e.getArg! 4)
    if e.isAppOfArity ``HMul.hMul 6 then
      if isLit 1 (e.getArg! 4) then return .done (e.getArg! 5)
      if isLit 1 (e.getArg! 5) then return .done (e.getArg! 4)
    return .done e)

/-- **Name what is owed** by what it is owed for: `bound_eps : ErrBound M eps f_eps`,
`overhead_ρ : Overhead M ρ t_ρ`. -/
def nameOwed (owed : Array Expr) : MetaM Unit := do
  for o in owed do
    let ty ← instantiateMVars (← inferType o)
    let some (kind, fn) := if ty.isAppOf ``ACLang.ErrBound then some ("bound", "f")
      else if ty.isAppOf ``ACLang.Overhead then some ("overhead", "t") else none | continue
    let what := ty.getArg! (ty.getAppNumArgs - 2)
    let tag := match what.getAppFn.constName? with
      | some (.str _ s) => s
      | _ => "it"
    o.mvarId!.setUserName (.mkSimple s!"{kind}_{tag}")
    let f := ty.appArg!
    if f.isMVar then f.mvarId!.setUserName (.mkSimple s!"{fn}_{tag}")

/-- The bound a proof of `ErrBound M ε f` establishes: `f`, its redexes reduced. -/
def boundOf (p : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType p)
  Core.betaReduce ty.appArg!

/-! ## Numbers -/

/-- **A real number, in floating point**, for display: arithmetic, `log`, `exp`, `sqrt`, casts;
definitions are unfolded. -/
partial def evalFloat (e : Expr) (sub : Expr → Option Expr := fun _ => none) :
    MetaM (Option Float) := do
  let e := (← instantiateMVars e).headBeta
  -- a constant fixed by `at`, or a conjectured quantity, wherever it appears, unfolded or not
  if let some v := sub e then return ← evalFloat v sub
  let bin (f : Float → Float → Float) : MetaM (Option Float) := do
    let some a ← evalFloat (e.getArg! 4) sub | return none
    let some b ← evalFloat (e.getArg! 5) sub | return none
    return some (f a b)
  match e.getAppFn.constName?, e.getAppNumArgs with
  | some ``HAdd.hAdd, 6 => bin (· + ·)
  | some ``HSub.hSub, 6 => bin (· - ·)
  | some ``HMul.hMul, 6 => bin (· * ·)
  | some ``HDiv.hDiv, 6 => bin (· / ·)
  | some ``HPow.hPow, 6 => bin Float.pow
  | some ``Max.max, 4 | some ``Min.min, 4 => do
    let some a ← evalFloat (e.getArg! 2) sub | return none
    let some b ← evalFloat (e.getArg! 3) sub | return none
    return some (if e.isAppOf ``Max.max then max a b else min a b)
  | some ``Neg.neg, 3 => return (← evalFloat (e.getArg! 2) sub).map (- ·)
  | some ``Inv.inv, 3 => return (← evalFloat (e.getArg! 2) sub).map (1 / ·)
  | some ``OfNat.ofNat, 3 => return (e.getArg! 1).rawNatLit?.map Nat.toFloat
  | some ``Nat.cast, 3 | some ``NatCast.natCast, 3 | some ``Int.cast, 3 => evalFloat (e.getArg! 2) sub
  | some `Real.log, 1 => return (← evalFloat (e.getArg! 0) sub).map Float.log
  | some `Real.exp, 1 => return (← evalFloat (e.getArg! 0) sub).map Float.exp
  | some `Real.sqrt, 1 => return (← evalFloat (e.getArg! 0) sub).map Float.sqrt
  | _, _ =>
    if let some n := e.rawNatLit? then return some n.toFloat
    if let some e' ← unfoldDefinition? e then return ← evalFloat e' sub
    let e' ← whnf e
    if e' != e then evalFloat e' sub else return none

/-- A non-negative number, to two decimals. -/
def fmt2 (x : Float) : String :=
  let n := (x * 100).round.toUInt64.toNat
  if n % 100 == 0 then toString (n / 100) else
    s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"

/-- A bound, in bits: the whole bits of the exponent as printed, so `2^-79` is 79 bits. -/
def bitsOf (x : Float) : String :=
  if x ≤ 0 then "0: perfect"
  else if x ≥ 1 then s!"{fmt2 x}: no security"
  else
    let k := -Float.log2 x
    s!"2^-{fmt2 k} ({((k * 100).round / 100).floor.toUInt64} bits)"


/-! ## A claim's statement and proof -/

/-- **What the claim `c` states** at its parameters `xs`: the core's constant it concludes
(`ConstructsAgainst`, `AdvConstructs`, `UCAdaptiveConstructs`), applied, through `c.statement`,
`concl` and the abbreviations. -/
partial def statementOf (c : Name) (xs : Array Expr) : MetaM Expr := do
  let rec /-- Unfold `e` until it is a constant of the core, within `fuel` unfoldings. -/ go (e : Expr) (fuel : Nat) : MetaM Expr := do
    if [``AC.ConstructsAgainst, ``AC.AdvConstructs, ``AC.UCAdaptiveConstructs].any e.isAppOf then
      return e
    let some e' ← withTransparency .all (unfoldDefinition? e) | throwError "`{c}` states {e}"
    if fuel == 0 then throwError "`{c}` states {e}"
    go e'.headBeta (fuel - 1)
  go (mkAppN (← mkConstWithLevelParams (c ++ `statement)) xs) 8

/-- **A proof of the claim `goal`** (`c.statement xs`): a theorem concluding it, free of `sorry`,
whose hypotheses are claims proved in turn — a pipeline's, by its steps'. -/
partial def claimProof (goal : Expr) (depth : Nat := 8) : MetaM (Option Expr) := do
  let some n := goal.getAppFn.constName? | return none
  if depth == 0 then return none
  for p in ← proofsOf n .anonymous do
    if p.usesSorry then continue
    let r? ← commitWhenSome? do
      let some (q, hs) ← applyThm p.thm goal | return none
      for h in hs do
        let some q' ← claimProof (← instantiateMVars (← inferType h)) (depth - 1) | return none
        unless ← isDefEq h q' do return none
      return some q
    if r?.isSome then return r?
  return none

/-! ## Bounding a claim -/

/-- The model `C` an error, or a family of errors, is stated in. -/
def modelOfErr (ε : Expr) : MetaM Expr := do
  forallTelescopeReducing (← inferType ε) fun xs _ => do
    let some D := xs.back? | throwError "not an error: {ε}"
    let P := (← whnfR (← inferType D)).getArg! 1
    return (← whnfR (← inferType P)).getArg! 0

/-- A cost model: given, written, or the trivial one. -/
inductive ModelRef where
  | expr (M : Expr)
  | stx (M : Term)
  | trivial

/-- The cost model, in the model the error `ε` is stated in. -/
def ModelRef.get (ε : Expr) : ModelRef → TermElabM Expr
  | .expr M => pure M
  | .stx M => do
    let M ← Term.elabTermEnsuringType M (← mkAppOptM ``ACLang.CostModel #[← modelOfErr ε, none, none, none, none])
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars M
  | .trivial => do mkAppOptM ``ACLang.CostModel.trivial #[← modelOfErr ε, none, none, none, none]

/-- The cost models the claim's assumptions are bounded in: those their discharges are stated in;
the trivial one, if a discharge holds against every distinguisher. -/
def modelsOf (c : Name) : MetaM (Array ModelRef) := do
  let env ← getEnv
  let byEps := (assumptionExt.getState env).foldl (fun m a (e, _) => m.insert e a) ({} : NameMap Name)
  let some used ← withClaimParts c fun _ _ ea es =>
      return (es.getUsedConstants ++ ea.getUsedConstants).filterMap byEps.find?
    | return #[]
  let mut ms : Array Expr := #[]
  let mut uniform := false
  for (thm, a) in (dischargeExt.getState env).toList do
    unless used.contains a do continue
    let M? ← forallTelescope (← getConstInfo thm).type fun _ b => do
      let 𝒟 := b.getArg! (b.getAppNumArgs - 6)
      if 𝒟.isAppOf ``Set.univ then return some none
      if 𝒟.isAppOf ``ACLang.CostModel.cls then
        let M := 𝒟.getArg! (𝒟.getAppNumArgs - 3)
        if !M.hasFVar then return some (some M)
      return none
    match M? with
    | some (some M) => unless ← ms.anyM (isDefEq · M) do ms := ms.push M
    | some none => uniform := true
    | none => pure ()
  return (if uniform then #[.trivial] else #[]) ++ ms.map .expr

/-- The errors `ea`, `es` of a claim, at an honest set `X` for an adaptive one: `k ea es X?`. -/
def atHonest {α : Type} (ea es : Expr) (adaptive : Bool)
    (k : Expr → Expr → Option Expr → TermElabM α) : TermElabM α := do
  if !adaptive then return ← k ea es none
  let .forallE n d _ _ ← whnfR (← inferType es) | throwError "not an adaptive error: {es}"
  withLocalDeclD n d fun X => k (mkApp ea X).headBeta (mkApp es X).headBeta (some X)

/-- Both errors bounded: proofs of `ErrBound M ea fa`, `ErrBound M es fs`, and what is owed. -/
def boundsNoted (M ea es : Expr) : TermElabM ((Expr × Expr) × Array Expr × Array String) := do
  let (r, st) ← (do return (← walk M ea, ← walk M es) : WalkM _).run {}
  nameOwed st.owed
  return (r, st.owed, st.notes.toList.eraseDups.toArray)

/-- Both errors bounded: proofs, and what is owed. -/
def bounds (M ea es : Expr) : TermElabM ((Expr × Expr) × Array Expr) := do
  let (r, owed, _) ← boundsNoted M ea es
  return (r, owed)

/-- Is the claim `c` adaptive? -/
def isAdaptive (c : Name) (xs : Array Expr) : MetaM Bool :=
  return (← statementOf c xs).isAppOf ``AC.AdvConstructs

/-- **The strength of `c`**, in `M` (or in every model its assumptions are bounded in): the two
bounds, what is owed, and — given values `at` for parameters and for the budget `b` — the bounds as
numbers. -/
def strengthLines (c : Name) (M? : Option Term) (at_ : Array (Name × Term) := #[]) :
    TermElabM (Array String) := do
  let Ms ← match M? with
    | some M => pure #[ModelRef.stx M]
    | none => modelsOf c
  if Ms.isEmpty then return #["  no cost model: no assumption of the claim is discharged in one"]
  let r? ← withClaimParts c fun xs _ ea es => do
    if (← statementOf c xs).isAppOf ``AC.UCAdaptiveConstructs then
      return #["  a `uc` claim: the core fixes its classes, so it has no strength in a cost model"]
    atHonest ea es (← isAdaptive c xs) fun ea es X? => do
      let mut out := #[]
      for Mr in Ms do
        let M ← Mr.get es
        let ((pa, ps), owed, notes) ← boundsNoted M ea es
        let ok ← try withTransparency .all (do check pa; check ps); pure true catch _ => pure false
        let (fa, fs) := (← boundOf pa, ← boundOf ps)
        let pre ← match X? with
          | some X => pure s!"{(← X.fvarId!.getUserName).eraseMacroScopes} ↦ "
          | none => pure ""
        let show_ (f : Expr) : TermElabM String := do withLocalDeclD `b (← budgetOf M) fun b => do
          return s!"{pre}b ↦ {← ppExpr (← tidy (f.beta #[b]))}"
        out := out ++ #[s!"  in {← ppExpr M}", s!"    security      {← show_ fs}",
          s!"    availability  {← show_ fa}"]
        unless ok do out := out.push "    (the bound did not check: report this)"
        for o in owed do
          out := out.push s!"    owed          {← ppExpr o} : {← ppExpr (← instantiateMVars (← inferType o))}"
        for n in notes do out := out.push s!"    note          {n}"
        unless at_.isEmpty do
          let mut (va, vs) := (fa, fs)
          let mut fixed := #[]
          -- the conjectures: each estimated quantity, replaced by its estimate
          let mut conj := #[]
          let mut conjs : Array (Name × Name) := #[]
          let mut consts : Array (Name × Expr) := #[]
          for (est, f) in (conjectureExt.getState (← getEnv)).toList do
            unless va.containsConst (· == f) || vs.containsConst (· == f) do continue
            let sub (e : Expr) : Expr := e.replace fun x =>
              if x.isConstOf f then some (mkConst est x.constLevels!) else none
            (va, vs) := (sub va, sub vs)
            conjs := conjs.push (est, f)
            conj := conj.push s!"{f} by {est}"
          for (n, t) in at_ do
            let e ← if n == `b then
              let e ← Term.elabTermEnsuringType t (← budgetOf M)
              (va, vs) := (va.beta #[e], vs.beta #[e])
              pure e
            else if let some x ← xs.findM? fun x => return (← x.fvarId!.getUserName) == n then
              let e ← Term.elabTermEnsuringType t (← inferType x)
              (va, vs) := (va.replaceFVar x e, vs.replaceFVar x e)
              pure e
            else if let some c ← (try some <$> realizeGlobalConstNoOverload (mkIdent n) catch _ => pure none) then
              -- a constant: every application of it, by the value (`Fintype.card := 2 ^ 256`)
              let ty ← forallTelescopeReducing (← getConstInfo c).type fun ys r =>
                return if ys.any (r.containsFVar ·.fvarId!) then none else some r
              let some ty := ty | throwErrorAt t "`{n}`'s values have no one type: give a parameter instead"
              let e ← Term.elabTermEnsuringType t ty
              let sub (v : Expr) : Expr := v.replace fun x => if x.getAppFn.isConstOf c then some e else none
              (va, vs) := (sub va, sub vs)
              consts := consts.push (c, e)
              pure e
            else throwErrorAt t "`{n}` is neither the budget `b`, a parameter of the claim, nor a constant"
            fixed := fixed.push s!"{n} = {← ppExpr (← instantiateMVars e)}"
          unless conj.isEmpty do
            out := out.push s!"    under conjecture {", ".intercalate conj.toList}: the best attack known, \
              not a theorem (the cost model does not measure time)"
          Term.synthesizeSyntheticMVarsNoPostponing
          -- what `at` fixes and the conjectures say, also inside definitions the bound unfolds to
          let sub (x : Expr) : Option Expr :=
            match consts.find? (x.getAppFn.isConstOf ·.1) with
            | some (_, v) => some v
            | none => (conjs.find? (x.getAppFn.isConstOf ·.2)).map fun (est, _) =>
                mkAppN (mkConst est x.getAppFn.constLevels!) x.getAppArgs
          let num (v : Expr) : TermElabM String := do
            let v ← instantiateMVars v
            let x ← if v.hasExprMVar || v.isLambda then pure none else evalFloat v sub
            return match x with
              | some x => bitsOf x
              | none => "not a number: fix the budget `b` and every parameter the bound depends on"
          out := out.push s!"    at {", ".intercalate fixed.toList}: security {← num vs}, \
            availability {← num va}, in floating point"
      return out
  return r?.getD #[]

/-! ## `#strength` and `strength` -/

/-- **`#strength c in M at x := v, …`**: how strong the claim `c` is in the cost model `M`. -/
syntax (name := strengthCmd) "#strength " ident (" in " term:max)?
  (" at " sepBy1(ident " := " term, ", "))? : command

/-- Elaborate `#strength`. -/
@[command_elab strengthCmd] def elabStrength : CommandElab := fun stx => do
  let st ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (stx[1]!.getId ++ `statement))
  liftTermElabM <| addConstInfo stx[1]! st
  let M? := (optGroup stx[2]!).map fun g => (⟨g[1]!⟩ : Term)
  let at_ := ((optGroup stx[3]!).map fun g => g[1]!.getSepArgs.map fun a => (a[0]!.getId, (⟨a[2]!⟩ : Term))).getD #[]
  let ls ← liftTermElabM <| strengthLines st.getPrefix M? at_
  logInfo m!"{"\n".intercalate ((← relText s!"strength of {st.getPrefix}") :: (← ls.mapM relText).toList)}"

/-- **Abstract what is left**: every metavariable of `es`, owed or not, becomes a hypothesis, those
that others' types mention first. -/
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

/-- **Bound a claim's errors and abstract what is owed**: `k hs pa ps`, `pa`, `ps` proofs of
`ErrBound`. For an adaptive claim they are families over the honest set `X`, and so is each
hypothesis `h : ∀ X, …`. -/
def boundErrors {α : Type} (M ea es : Expr) (adaptive : Bool)
    (k : Array Expr → Expr → Expr → TermElabM α) : TermElabM α := do
  if !adaptive then
    let ((pa, ps), _) ← bounds M ea es
    return ← withOwed #[← inferType pa, pa, ← inferType ps, ps] fun hs => do
      k hs (← instantiateMVars pa) (← instantiateMVars ps)
  let .forallE xn xd _ _ ← whnfR (← inferType es) | throwError "not an adaptive error: {es}"
  -- at a local `X`, everything abstracted over `X` and the hypotheses before it
  let (hyps, Pa, Ps) ← withLocalDeclD xn xd fun X => do
    let ((pa, ps), _) ← bounds M (mkApp ea X).headBeta (mkApp es X).headBeta
    withOwed #[← inferType pa, pa, ← inferType ps, ps] fun hs => do
      let hyps ← (Array.range hs.size).mapM fun i => do
        return ((← hs[i]!.fvarId!.getUserName),
          ← mkLambdaFVars (#[X] ++ hs.extract 0 i) (← instantiateMVars (← inferType hs[i]!)))
      let abs (p : Expr) := do mkLambdaFVars (#[X] ++ hs) (← instantiateMVars p)
      return (hyps, ← abs pa, ← abs ps)
  -- then each hypothesis for every `X`
  let rec /-- Introduce the hypotheses one at a time, then the errors' bounds, for every budget. -/ go : List (Name × Expr) → Array Expr → TermElabM α
    | [], Hs => do
      let at_ (f : Expr) := withLocalDeclD xn xd fun X => do
        mkLambdaFVars #[X] (f.beta (#[X] ++ Hs.map (mkApp · X)))
      k Hs (← at_ Pa) (← at_ Ps)
    | (n, τ) :: rest, Hs => do
      let ty ← withLocalDeclD xn xd fun X => do mkForallFVars #[X] (τ.beta (#[X] ++ Hs.map (mkApp · X)))
      withLocalDeclD n ty fun H => go rest (Hs.push H)
  go hyps.toList #[]

/-- **`c.strength`, its type and proof**: for every budget `b` of `M`, the claim against the
distinguishers within `b`, within its errors' bounds at `b` — an ac-core statement. Its hypotheses:
the claim's parameters, the claim itself when no proof of it is in scope, and what is owed. -/
def strengthDecl (c : Name) (Mstx : Term) : TermElabM (Expr × Expr) := do
  let some r ← withClaimParts c fun xs _ ea es => do
      let st ← statementOf c xs
      if st.isAppOf ``AC.UCAdaptiveConstructs then
        throwError "`{c}` is a `uc` claim: the core fixes its classes, so it has no strength in a cost model"
      let adaptive := st.isAppOf ``AC.AdvConstructs
      let M ← (ModelRef.stx Mstx).get es
      let args := st.getAppArgs
      let lem := if adaptive then ``ACLang.advConstructs_within
        else if args[args.size - 10]!.isAppOf ``Set.univ && args[args.size - 9]!.isAppOf ``Set.univ then
          ``ACLang.constructs_within
        else ``ACLang.constructsAgainst_within
      let claim := mkAppN (← mkConstWithLevelParams (c ++ `statement)) xs
      let body (h : Expr) : TermElabM (Expr × Expr) := boundErrors M ea es adaptive fun hs pa ps => do
        withLocalDeclD `b (← budgetOf M) fun b => do
          let p ← mkAppHere lem #[h, pa, ps, b]
          let t ← Core.betaReduce (← instantiateMVars (← inferType p))
          return (← mkForallFVars (hs.push b) t, ← mkLambdaFVars (hs.push b) p)
      let (t, v) ← match ← claimProof claim with
        | some p => body p
        | none => withLocalDeclD `claim claim fun h => do
          let (t, v) ← body h
          return (← mkForallFVars #[h] t, ← mkLambdaFVars #[h] v)
      return (← mkForallFVars xs t, ← mkLambdaFVars xs v)
    | throwError "`{c}` is not a claim"
  return r

/-- **Declare `c.strength`**, checked to be one of the core's statements. -/
def declareStrength (c : Name) (Mstx : Term) : TermElabM Unit := do
  let (ty, val) ← strengthDecl c Mstx
  let (ty, val) := (← instantiateMVars ty, ← instantiateMVars val)
  if ty.hasMVar || val.hasMVar then throwError "the bound has unresolved parts: {ty}"
  let ls := (collectLevelParams {} ty).params.toList
  addDecl (.thmDecl { name := c ++ `strength, levelParams := ls, type := ty, value := val })
  checkSecurity (c ++ `strength)

end ACLang.Elab

namespace AcSpec

open Lean Elab Command ACLang.Elab

/-- The non-reserved keyword `strength`. -/
def kwStrength : ParserDescr := .nonReservedSymbol "strength" true

/-- **`strength c in M`**: declare `c.strength`, the claim `c` against the distinguishers within
each budget of the cost model `M`, within its errors' bounds, with what nothing provides as
hypotheses. -/
scoped syntax (name := acStrength) kwStrength ident " in " term : command

/-- Elaborate `strength c in M`. -/
@[command_elab acStrength] def elabStrengthDecl : CommandElab := fun stx => do
  let st ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (stx[1]!.getId ++ `statement))
  liftTermElabM <| addConstInfo stx[1]! st
  liftTermElabM <| declareStrength st.getPrefix ⟨stx[3]!⟩

/-- `/-- … -/ strength c in M`: documents `c.strength`. -/
scoped syntax (name := docStrength) docComment kwStrength ident " in " term : command

/-- Elaborate `/-- … -/ strength c in M`. -/
@[command_elab docStrength] def elabDocStrength : CommandElab := fun stx => do
  elabStrengthDecl (.node stx.getHeadInfo ``acStrength stx.getArgs[1:].toArray)
  let st ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (stx[2]!.getId ++ `strength))
  liftTermElabM <| addDocString st mkNullNode (TSyntax.mk stx[0])

end AcSpec
