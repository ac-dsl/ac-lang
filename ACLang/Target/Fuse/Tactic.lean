/-
# `fuse`: a world, as one classical resource

`fuse_q [N, …]` proves `W.q = ?F` for a world `W` the language built, assigning `?F` the fused
form `(h.res i).toConv.q ≫ (relay ρ).q`: one classical resource on the classical face of `W`'s
interface, behind the relay `ρ` that face's form fixes (none when the interface is a face already) —
so two worlds on one interface fuse to resources on one classical face, which a coupling compares.
For a converter between classical faces (a simulator against blockers), `?F` is one classical
converter, its relays absorbed.

`N, …` are declarations of the language (each standing for the systems it generated, `generatedOf`)
or abbreviations of the proof's own; they are unfolded, and the world is put in a line by the core's
structural lemmas. The line is then folded from the left, each piece absorbed by `fuse_conv_q` or
`fuse_beside_q`, the relay between two pieces taken as it stands and its ports' types proved port by
port (`ports_rfl`). No step computes a world's step: the proof is the chain of lemmas, proved once.
Each rewrite is aimed at its piece (`arg`), and tidying skips the converter folded so far, the largest
term of the line: so the cost grows with the line, not with its square.
-/
import ACLang.Target.Fuse.Basic
import ACLang.Editor.Panel

namespace ACLang.Fuse

open Lean Meta Elab Tactic CategoryTheory MonoidalCategory

/-- The head of a constant's type's conclusion: `AC.Converter` for a system, `ACLang.CIface.Handler`
for a handler, `ACLang.Eff` for a preparation. -/
def conclHead (n : Name) : MetaM Name := do
  forallTelescope (← getConstInfo n).type fun _ b => return b.getAppFn.constName?.getD .anonymous

/-- **What the declarations `ids` generated**, of the kinds `ks` (`conclHead`): a declaration of the
language stands for what it generated, so a proof names `SEC`, not `SEC.res`; any other name (an
abbreviation of the proof's own) stands for itself if `others`. With `eqDef`, each stands as its
equation `N.eq_def`, which unfolds it sealed. -/
def generatedOf (ids : Array Ident) (ks : List Name) (others := true) (eqDef := false) :
    TacticM (Array Ident) := do
  let m := ACLang.Elab.sealedExt.getState (← getEnv)
  let ns ← getCurrNamespace
  let openNs := (← getOpenDecls).filterMap fun
    | .simple n _ => some n
    | _ => none
  ids.foldlM (init := #[]) fun acc id => do
    let curCands := (List.range (ns.components.length + 1)).reverse.map fun k =>
      (ns.components.take k).foldl Name.append .anonymous ++ id.getId
    let openCands := openNs.map (· ++ id.getId)
    let resolved ← match ← observing? (realizeGlobalConstNoOverload id.raw) with
      | some n => pure [n]
      | none => pure []
    let some gs := (curCands ++ resolved ++ openCands).findSome? m.find?
      | return if others then acc.push id else acc
    let gs ← gs.filterM fun g => return ks.contains (← conclHead g)
    -- a sealed definition is unfolded by its equation, which `simp` rewrites with whatever the seal
    return acc ++ gs.map fun g => mkIdent (`_root_ ++ (if eqDef then g ++ `eq_def else g))

/-- `a ≫ rest`, as `(a, rest)`. -/
def splitComp? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``CategoryStruct.comp 7 then some (e.getArg! 5, e.getArg! 6) else none

/-- `Converter.q x`, as `x`. -/
def qOf? (e : Expr) : Option Expr :=
  if e.isAppOf ``AC.Converter.q then some e.appArg! else none

/-- `relay m`, as `m`. -/
def relayOf? (e : Expr) : Option Expr :=
  if e.isAppOf ``AC.Converter.relay then some e.appArg! else none

/-- `CIface.Handler.conv i h`, as the converter. -/
def isConv (e : Expr) : Bool := e.isAppOf ``ACLang.CIface.Handler.conv

/-- `f ▷ X.q`, as `(f, X)`. -/
def whiskerOf? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOf ``MonoidalCategoryStruct.whiskerRight then
    match qObj? e.appArg! with
    | some X => some (e.appFn!.appArg!, X)
    | none => none
  else none
where
  /-- The interface `P` of an `Interface.q P`. -/
  qObj? (o : Expr) : Option Expr :=
    if o.isAppOf ``AC.Interface.q then some o.appArg! else none

/-- The classical face `A` with `A.iface` the interface `X`, written; and relabellings
`ρ : A.iface → X`, `ρ' : X → A.iface`, or `none` if `X` is `A.iface` already. -/
partial def classical (X : Expr) : TacticM (Term × Option (Term × Term)) := do
  let X ← instantiateMVars X
  if X.isAppOf ``ACLang.CIface.iface then return (← Term.exprToSyntax X.appArg!, none)
  if X.isAppOf ``AC.Interface.empty then
    return (← `(ACLang.CIface.empty), some (← `(ACLang.emptyRelabel'), ← `(ACLang.emptyRelabel)))
  if X.isAppOf ``AC.Interface.sum then
    let (A₁, r₁) ← classical X.appFn!.appArg!
    let (A₂, r₂) ← classical X.appArg!
    let A ← `(ACLang.CIface.sum $A₁ $A₂)
    let (ρ₁, ρ₁') ← match r₁ with
      | some r => pure r
      | none => do pure (← `(AC.Relabel.id _), ← `(AC.Relabel.id _))
    let (ρ₂, ρ₂') ← match r₂ with
      | some r => pure r
      | none => do pure (← `(AC.Relabel.id _), ← `(AC.Relabel.id _))
    return (A, some (← `((ACLang.CIface.sumRelabel $A₁ $A₂).comp (AC.Relabel.sum $ρ₁ $ρ₂)),
      ← `((AC.Relabel.sum $ρ₁' $ρ₂').comp (ACLang.CIface.sumRelabel' $A₁ $A₂))))
  -- an abbreviation: unfold it
  if let some X' ← unfoldDefinition? X then return ← classical X'
  throwError "fuse: {X} is not an interface of classical faces"

/-- The faces of a classical converter `conv i h : Converter I.iface O.iface`. -/
def facesOf (conv : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnfR (← inferType conv)
  let n := ty.getAppNumArgs
  let some (P, Q) := (if ty.isAppOf ``AC.Converter then some (ty.getArg! (n - 2), ty.getArg! (n - 1)) else none)
    | throwError "fuse: not a converter {conv}"
  return (P.appArg!, Q.appArg!)

/-- The line being folded: the right-hand side of the hypothesis `fuse_h : W.q = line`. -/
def lhs : TacticM Expr := withMainContext do
  let some d := (← getLCtx).findFromUserName? `fuse_h | throwError "fuse: lost the hypothesis"
  let some (_, _, l) := (← instantiateMVars d.type).eq? | throwError "fuse: the goal is not an equation"
  return l

/-- Run a rewrite on the left-hand side only: the right-hand side is the answer, assigned at the end. -/
def run (c : TSyntax `conv) : TacticM Unit := do
  evalTactic (← `(tactic| conv at $(mkIdent `fuse_h):ident => rhs; $c:conv))

/-- The line with the proofs nested in it abstracted into lemmas (defeq, by proof irrelevance). Each
step's side conditions (`ports_rfl`) are proof terms that repeat the composite relabelling for every
port, and the next step's handler contains them: shared as a DAG, but a tree of millions of nodes
(Wide8: 24M nodes against 9k distinct) that every traversal not aware of sharing pays for. -/
def abstractLine : TacticM Unit := withMainContext do
  let some d := (← getLCtx).findFromUserName? `fuse_h | throwError "fuse: lost the hypothesis"
  let ty ← Lean.Meta.abstractNestedProofs (← instantiateMVars d.type)
  replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq d.fvarId ty]

/-- Lemmas for `simp`, named in full: a name quoted in a tactic carries its scopes, and `simp` would
elaborate it as a term rather than take the declaration, at a cost (a fifth of a proof's, measured). -/
def lemmas (ns : Array Name) : TacticM (Array Ident) := pure (ns.map mkIdent)

/-- What tidying merges: adjacent relays, re-associated to the right. -/
def tidySet : Array Name := #[``Category.assoc, ``AC.q_relay_comp_assoc, ``AC.q_relay_comp,
  ``comp_whiskerRight, ``AC.q_parL_relay]

/-- Merge adjacent relays, re-associated to the right. -/
def tidy : TacticM Unit := do
  let ls ← lemmas tidySet
  run (← `(conv| try simp only [$[$ls:ident],*]))

/-- `tidy`, past the line's converter only: a step changes nothing before it, and the converter is
the largest term of the line. -/
def tidyRest : TacticM Unit := do
  let ls ← lemmas tidySet
  run (← `(conv| try (arg 2; arg 2; simp only [$[$ls:ident],*])))

/-- **One step of the fold**: the line is `(relay e).q ≫ (h.conv i).q ≫ rest`. -/
def step : TacticM Bool := do
  let some (_, rest) := splitComp? (← lhs) | return false
  let some (hq, rest) := splitComp? rest | return false
  let some hconv := qOf? hq | return false
  unless isConv hconv do return false
  let (_, O) ← facesOf hconv
  let O ← Term.exprToSyntax O
  -- the next piece, with the relay before it
  let (b, piece) ← match splitComp? rest with
    | some (x, rest') => match qOf? x >>= relayOf? with
      | some b => match splitComp? rest' with
        | some (p, _) => pure (b, p)
        | none =>
          -- the last piece: the relay that does nothing after it
          let ps ← Term.exprToSyntax rest'
          run (← `(conv| (arg 2; arg 2; arg 2; rw [fuse_relay_id_end_q (f := $ps)])))
          return true
      | none =>
        -- two pieces with no relay between them: the one that does nothing
        let hs ← Term.exprToSyntax hq
        run (← `(conv| (arg 2; rw [fuse_relay_id_q (f := $hs)])))
        return true
    | none => return false
  let bs ← Term.exprToSyntax b
  if let some c := qOf? piece then
    unless isConv c do return false
    let (M, _) ← facesOf c
    let M ← Term.exprToSyntax M
    run (← `(conv| rw [fuse_conv_q_assoc (O := $O) (M := $M) (m := $bs) (by ports_rfl) (by ports_rfl)]))
    return true
  if let some (f, X) := whiskerOf? piece then
    let some c := qOf? f | return false
    unless isConv c do return false
    let (M, _) ← facesOf c
    let M ← Term.exprToSyntax M
    let (A, conj) ← classical X
    if let some (ρ, ρ') := conj then
      let fs ← Term.exprToSyntax f
      -- at the piece only: elsewhere `rw` would try every other whisker of the line
      run (← `(conv| (arg 2; arg 2; arg 2; arg 1; rw [q_whiskerRight_conj (f := $fs) $ρ $ρ' (by ports_rfl)])))
      tidyRest
      return true
    run (← `(conv| rw [fuse_beside_q_assoc (O := $O) (M := $M) (A := $A) (m := $bs) (by ports_rfl)
      (by ports_rfl)]))
    return true
  return false

/-- **`fuse_q [N, …]`**: `W.q = ?F`, `?F` the world as one classical resource behind a relay. -/
syntax (name := fuseQ) "fuse_q" (" [" ident,* "]")? : tactic

/-- The fold behind `fuse_q`: simp the world to a line of relays and classical converters, absorb one
piece at a time (`step`), abstracting the line's proofs after each. -/
@[tactic fuseQ] def evalFuseQ : Tactic := fun stx => do
  let names ← generatedOf ((if stx[1].getNumArgs > 0 then stx[1][1].getSepArgs else #[]).map
    (⟨·⟩ : Syntax → Ident)) [``AC.Converter, ``AC.Resource]
  let some (_, W, _) := (← whnfR (← getMainTarget)).eq? | throwError "fuse: the goal is not an equation"
  let Ws ← Term.exprToSyntax W
  -- a world (from nothing), or a converter between two interfaces
  let isWorld : TacticM Bool := do
    return (← whnfR (← inferType W)).appFn!.appArg!.appArg!.isAppOf ``AC.Interface.empty
  evalTactic (← `(tactic| have $(mkIdent `fuse_h):ident : $Ws = $Ws := rfl))
  let ls ← lemmas #[``AC.Converter.q_comp, ``AC.Converter.q_parL, ``AC.Converter.pair, ``AC.Converter.par,
    ``AC.Converter.absorbR, ``AC.Converter.absorbL, ``fuse_unsum_q, ``q_parR_braid, ``comp_whiskerRight,
    ``AC.q_parL_relay, ``q_whiskerRight_whiskerRight, ``Category.assoc, ``AC.q_relay_comp_assoc,
    ``AC.q_relay_comp]
  run (← `(conv| simp only [$[$names:ident],*, $[$ls:ident],*]))
  for _ in [0:64] do
    try run (← `(conv| rw [fuse_res_q])) catch _ => break
  tidy
  -- one classical converter already: nothing to fuse
  if (qOf? (← lhs)).any isConv then
    evalTactic (← `(tactic| exact $(mkIdent `fuse_h):ident))
    return
  -- a world built from nothing starts with a relay; a converter, with the one that does nothing
  if let some (x, _) := splitComp? (← lhs) then
    if let some m := qOf? x >>= relayOf? then
      let ms ← Term.exprToSyntax m
      unless m.isAppOf ``ACLang.emptyRelabel || !(← isWorld) do
        run (← `(conv| rw [fuse_start_q_assoc (m := $ms)]))
    else if (qOf? x).any isConv then
      run (← `(conv| (arg 1; rw [fuse_conv_start_q])))
      tidy
  let mut n := 0
  while ← step do
    tidyRest
    abstractLine
    n := n + 1
  -- the last relay, onto the classical face of the world's interface, absorbed
  let P := (← whnfR (← inferType W)).appArg!.appArg!
  let some (e, rest) := splitComp? (← lhs) | throwError "fuse: the fold did not finish"
  let some (hq, rest) := splitComp? rest | throwError "fuse: the fold did not finish"
  let some hconv := qOf? hq | throwError "fuse: the fold did not finish"
  let some b := qOf? rest >>= relayOf? | throwError "fuse: the fold did not finish: {rest}"
  let (I, O) ← facesOf hconv
  let (Os, bs) := (← Term.exprToSyntax O, ← Term.exprToSyntax b)
  unless ← isWorld do
    -- a converter: both relays absorbed, onto the classical faces of its interfaces
    let some e := qOf? e >>= relayOf? | throwError "fuse: the fold did not finish"
    let (N, none) ← classical (← whnfR (← inferType W)).appFn!.appArg!.appArg!
      | throwError "fuse: the converter's lower interface is not a classical face"
    let (O', none) ← classical P | throwError "fuse: the converter's upper interface is not a classical face"
    let (Is, es) := (← Term.exprToSyntax I, ← Term.exprToSyntax e)
    run (← `(conv| rw [fuse_conv_end_q (N := $N) (I := $Is) (O := $Os) (O' := $O') (e := $es) (b := $bs)
      (by ports_rfl) (by ports_rfl) (by ports_rfl) (by ports_rfl)]))
    evalTactic (← `(tactic| exact $(mkIdent `fuse_h):ident))
    return
  let (A, conj) ← classical P
  match conj with
  | none => run (← `(conv| rw [← fuse_res_q_assoc, fuse_mapPorts_q (O := $Os) (A := $A) (m := $bs)
      (by ports_rfl) (by ports_rfl)]))
  | some (ρ, ρ') => run (← `(conv| rw [← fuse_res_q_assoc, fuse_mapPorts_conj_q (O := $Os) (A := $A)
      (m := $bs) $ρ $ρ' (by ports_rfl) (by ports_rfl) (by ports_rfl)]))
  evalTactic (← `(tactic| exact $(mkIdent `fuse_h):ident))

/-- **`split_port j`**: split the port `j` down to its tags — sums, then each face's tags (which
`rintro ⟨⟩` does not split); an empty face closes its case. -/
elab "split_port " j:ident : tactic => withMainContext do
  let x ← getFVarId j
  replaceMainGoal (← ACLang.splitPort (← getMainGoal) x)

end ACLang.Fuse
