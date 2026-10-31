/-
# What a claim trusts

**`#budget c`** answers *what am I trusting, and how much of it is proved?* For the claim `c`, and
through a pipeline for each step it is made of:
- each step's error, `exact` when it is `0`, and the assumptions it names;
- the total errors, as the claim states them;
- each step's proof: its status, its theorem, and what that theorem needs besides (its *side
  conditions*);
- each assumption: discharged, by a theorem tagged `@[discharges a]`, or not.

An assumption's error is the exact distance between its two resources: nothing says it is small. A
theorem that bounds it is tagged **`@[discharges a]`**, and it must say so in the core's terms: it
concludes `AC.Secure 𝒟 X (Converter.id _) Y (Converter.id _) ε`, `a`'s second resource secure as its
first's ideal, with nothing to build and nothing to simulate, against a class `𝒟` — every
distinguisher, or a cost model's `M.cls b` for every budget `b`. Anything else is rejected.

A step whose resources are its assumption's two resources **lifts** the assumption — it turns a
statement about resources into a step a pipeline can use — and the budget says so: that is a fine
thing for a claim to do, but it is not a proof of anything.

Like the leakage report, the budget is an output, never a check. It is shown folded on every claim's
panel, where it sees only what precedes the claim; `#budget c` in a file that imports the proofs
sees them all.
-/
import ACLang.Editor.Panel

namespace ACLang.Elab

open Lean Elab Command Meta

/-! ## Discharges -/

/-- Every theorem declared to discharge an assumption, and the assumption. -/
initialize dischargeExt : Registry Name ← mkRegistry id

/-- The assumption `n` names, seen from the current namespace: its name, error and resources. -/
def findAssumption (n : Name) : CoreM (Option (Name × Name × Syntax × Syntax)) := do
  let m := assumptionExt.getState (← getEnv)
  let rec /-- The innermost namespace, outwards, in which `n` names an assumption. -/ go : Name → Option (Name × Name × Syntax × Syntax)
    | .anonymous => (m.find? n).map (n, ·)
    | ns@(.str p _) | ns@(.num p _) => ((m.find? (ns ++ n)).map (ns ++ n, ·)).orElse fun _ => go p
  return go (← getCurrNamespace)

/-- Is `e` `Converter.id _`? -/
def isIdConv (e : Expr) : Bool := e.isAppOf ``AC.Converter.id

/-- **Does `thm` discharge the assumption with error `eps`?** Its conclusion, after its binders, must
be `AC.Secure 𝒟 X id Y id ε` with `X`, `Y` the assumption's resources: `eps` is the distance
between them. -/
def checkDischarge (thm eps : Name) (a : Name) : MetaM Unit := do
  forallTelescope (← getConstInfo thm).type fun _ b => do
    let args := b.getAppArgs
    unless b.isAppOf ``AC.Secure && args.size ≥ 6 && isIdConv args[args.size - 4]! &&
        isIdConv args[args.size - 2]! do
      throwError "a discharge of `{a.getString!}` concludes `AC.Secure 𝒟 X (AC.Converter.id _) Y \
        (AC.Converter.id _) ε`: its two resources, with nothing to build and nothing to simulate"
    let (X, Y) := (args[args.size - 5]!, args[args.size - 3]!)
    let e ← mkConstWithFreshMVarLevels eps
    let n := (← lambdaTelescope ((← getConstInfo eps).value?.getD e) fun xs _ => pure xs.size) - 1
    let (ms, _, _) ← forallMetaBoundedTelescope (← inferType e) n
    -- the distinguisher's interface is the theorem's, so that unification finds `eps`'s parameters
    let some P := (← whnfR (← inferType X)).getAppArgs.back? | throwError "not a resource: {X}"
    let ok ← withTransparency .all <| withLocalDeclD `D (← mkAppM ``AC.Distinguisher #[P])
      fun D => do try isDefEq (mkApp (mkAppN e ms) D) (← mkAppM ``AC.dist #[D, X, Y]) catch _ => pure false
    unless ok do throwError "the theorem is about other resources than `{a.getString!}`'s"

/-- **`@[discharges a]`**: the theorem bounds the assumption `a`'s error, as a security statement. -/
syntax (name := discharges) &"discharges " ident : attr

initialize registerBuiltinAttribute {
  name := `discharges
  descr := "a theorem bounding an assumption's error, as an ac-core security statement"
  add := fun decl stx _ => do
    let some (a, eps, _) ← findAssumption stx[1]!.getId
      | throwErrorAt stx[1]! "`{stx[1]!.getId}` is not an assumption"
    MetaM.run' (checkDischarge decl eps a)
    modifyEnv (dischargeExt.addEntry · (decl, a))
}

/-! ## The budget -/

/-- The steps a claim is made of, all the way down: itself, if it is not a pipeline. -/
partial def leavesOf (c : Name) : MetaM (Array Name) := do
  let s ← stepsOf c
  if s.isEmpty then return #[c]
  s.foldlM (fun acc s => return (← leavesOf s).foldl (fun acc l => if acc.contains l then acc else acc.push l) acc) #[]

/-- Is an error literally `0`, at every distinguisher? -/
def isZeroErr (e : Expr) : MetaM Bool := lambdaTelescope e fun _ b => do
  let b ← instantiateMVars b
  return b.isAppOfArity ``OfNat.ofNat 3 && b.appFn!.appArg!.rawNatLit? == some 0

/-- The resources a resource expression names. -/
def resTerms (r : Syntax) : Array Syntax :=
  let r := if r.getKind == choiceKind then (r.getArgs.find? (·.isOfKind ``AcSpec.bundle)).getD r[0]! else r
  if r.isOfKind ``AcSpec.bundle then
    (collectKind ``AcSpec.comp r).map (·[2]!)
  else #[r[0]!]

/-- Pad every column but the last to its widest cell. -/
def table (rows : Array (Array String)) : Array String :=
  let w := rows.foldl (fun w r => r.mapIdx fun i c => max c.length (w[i]?.getD 0)) #[]
  rows.map fun r => String.join (r.mapIdx fun i c =>
    if i + 1 == r.size then c else c.pushn ' ' (w[i]!.max c.length - c.length + 3)).toList |>.trimAsciiEnd.toString

/-- **The budget of a claim**, as lines. -/
def budget (c : Name) : MetaM (Array String) := do
  let env ← getEnv
  let assumptions := assumptionExt.getState env
  let byEps := assumptions.foldl (fun m a (e, _) => m.insert e a) ({} : NameMap Name)
  let leaves ← leavesOf c
  let mut steps := #[]
  let mut used : Array Name := #[]
  let mut proved := 0
  let mut sides := 0
  for l in leaves do
    let some (err, as) ← withClaimParts l fun xs _ ea es => do
        let as := (es.getUsedConstants ++ ea.getUsedConstants).filterMap byEps.find?
        let (zs, za) := (← isZeroErr es, ← isZeroErr ea)
        let (ps, pa) := (toString (← printAt xs es).1, toString (← printAt xs ea).1)
        let err := if zs && za then "exact" else ps ++ (if za then "" else s!", available within {pa}")
        return (err, as.foldl (fun acc a => if acc.contains a then acc else acc.push a) #[])
      | continue
    -- a step lifts its assumption when its resources are the assumption's
    let lifts := as.filter fun a => Id.run do
      let some (_, x, y) := assumptions.find? a | return false
      let some (r, t, _) := (claimExt.getState env).find? l | return false
      let (rs, ts) := (resTerms r, #[t[2]!])
      return (rs.size == 1 && ((synEq rs[0]! x && synEq ts[0]! y) || (synEq rs[0]! y && synEq ts[0]! x)))
    used := as.foldl (fun acc a => if acc.contains a then acc else acc.push a) used
    let ps ← proofsOf (l ++ `statement) (l ++ `proof)
    let (st, thm, needs) := match ps.find? (!·.usesSorry), ps[0]? with
      | some p, _ => ("proved", toString p.thm, p.needs)
      | none, some p => ("sorry", toString p.thm, p.needs)
      | none, none => ("open", "", #[])
    if st == "proved" then proved := proved + 1
    sides := sides + needs.size
    let tag := if as.isEmpty then "" else s!"[{", ".intercalate (as.map fun a =>
      (if lifts.contains a then "lifts " else "") ++ toString a.getString!).toList}]"
    steps := steps.push (← #[toString l, err, tag, st, thm].mapM relText)
    for n in needs do steps := steps.push #["", "", "", "", ← relText s!"needs {n}"]
  let (εa, εs) := ((← withClaimParts c fun xs _ ea es => return ((← printAt xs ea).1, (← printAt xs es).1))).getD ("?", "?")
  let (εa, εs) := (← relText (toString εa), ← relText (toString εs))
  let plural (n : Nat) (s : String) := if n == 0 then s!"no {s}" else if n == 1 then s!"1 {s}" else s!"{n} {s}s"
  let mut out := #[← relText s!"budget of {c}", "  steps"] ++ (table steps).map ("    " ++ ·) ++
    #["  total", s!"    security      {εs}", s!"    availability  {εa}",
      s!"  {plural used.size "assumption"} over {plural leaves.size "step"}; {proved} of {leaves.size} \
        proved; {plural sides "side condition"}"]
  unless used.isEmpty do
    out := out.push "  assumptions"
    let rows ← used.mapM fun a => do
      let some (eps, _) := assumptions.find? a | return #[toString a, ""]
      let ds := (dischargeExt.getState env).foldl (fun acc t a' => if a' == a then acc.push t else acc) #[]
      let ds ← ds.mapM fun t => return s!"{if (← collectAxioms t).contains ``sorryAx then "sorry in" else "discharged by"} {t}"
      let whence := match env.getModuleIdxFor? eps with
        | some i => toString env.header.moduleNames[i.toNat]!
        | none => "this file"
      #[toString a, toString eps.getString!, whence, if ds.isEmpty then "not discharged" else ", ".intercalate ds.toList].mapM relText
    out := out ++ (table rows).map ("    " ++ ·)
  return out

/-- **`#budget c`**: what the claim `c` trusts, and how much of it is proved. -/
syntax (name := budgetCmd) "#budget " ident : command

/-- Elaborate `#budget`. -/
@[command_elab budgetCmd] def elabBudget : CommandElab := fun stx => do
  let st ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (stx[1]!.getId ++ `statement))
  liftTermElabM <| addConstInfo stx[1]! st
  let ls ← liftTermElabM <| budget st.getPrefix
  logInfo m!"{"\n".intercalate ls.toList}"

end ACLang.Elab
