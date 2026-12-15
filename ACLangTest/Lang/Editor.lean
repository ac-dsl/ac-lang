/-
# Panels, statuses and `#generated`

Each declaration's panel, as text (`acspec.showPanels`), and the generated Lean of one declaration.
A panel sees what precedes it: `BELL`'s blocking converter is declared after it, and a claim's proof
after the claim.
-/
import ACLangTest.Lang.Protocol

open AcSpec ACLang

noncomputable section

namespace ACLangTest.Editor

model ACLangTest.KlPMF

set_option acspec.showPanels true in
/--
info: resource BELL
  A bell either party can ring.
  Eve hears how often it rang.

  port  question              answer
  A     Ring                  Rung
  B     Ring                  Rung
  E     Count                 Rang Nat

  state       rung : Nat
  benign      (none)
-/
#guard_msgs in
resource BELL where
  -- A bell either party can ring.
  -- Eve hears how often it rang.
  interface A : Ring => Rung
  interface B : Ring => Rung
  interface E : Count => Rang Nat
  state rung : Nat := 0
  rule ring (i in {A, B}): on i.Ring do rung := rung + 1
                                        reply i.Rung
  rule count: on E.Count do reply E.Rang rung

blocking quiet for E of BELL := skip

-- What a declaration generated is sealed; `unseal_spec` unseals all of it, for a proof that
-- computes with it.
unseal_spec BELL in
example : BELL.res = ACLang.CIface.Handler.res BELL.init BELL.handler := rfl

/--
info: leakage of BELL
  A.Ring   nothing
  B.Ring   nothing
  E.Count  reveals    rung   (count)
           learns of  A.Ring, B.Ring
-/
#guard_msgs in
#leakage BELL

-- #region leakage
resource COM where
  -- Commit to a bit, open it later; the receiver and Eve peek.
  interface C
    Commit Bool => Committed
    Open => Opened
  interface R : Peek => Seen (Option (Option Bool))
  interface E : Peek => Seen (Option (Option Bool))
  state stored : Option Bool := none
  state opened : Bool := false
  rule commit: on C.Commit b requires stored is none do
    stored := some b
    reply C.Committed
  rule open_: on C.Open requires stored is some and not opened do
    opened := true
    reply C.Opened
  rule peek_empty (i in {R, E}): on i.Peek requires stored is none do reply i.Seen none
  rule peek_sealed (i in {R, E}): on i.Peek requires not opened do reply i.Seen (some none)
  rule peek_open (i in {R, E}): on i.Peek do reply i.Seen (some stored)

/--
info: leakage of COM
  C.Commit  nothing
  C.Open    nothing
  R.Peek    reveals    stored   (peek_open)
            by guard   stored, opened   (peek_empty, peek_sealed)
            learns of  C.Commit, C.Open
  E.Peek    the same as R.Peek
-/
#guard_msgs in
#leakage COM
-- #endregion

set_option acspec.showPanels true in
/--
info: protocol ring
  assumes bell : BELL
  builds  bell : BELL
  converter alice at A :=
  converter bob at B :=
-/
#guard_msgs in
protocol ring where
  assumes bell : BELL
  builds  bell : BELL
  converter alice at A :=
    on out.Ring =>
      bell.Ring
      reply out.Rung
  converter bob at B :=
    on out.Ring =>
      bell.Ring
      reply out.Rung

set_option acspec.showPanels true in
/--
info: claim ring_secure    open
  [ bell : BELL ] -[ ring, 0 ]-> bell : BELL

  no theorem concluding the statement is in scope here

  security      D ↦ 0
  availability  D ↦ 0
  simulator     ring_secure.sim
-/
#guard_msgs in
claim ring_secure : [ bell : BELL ] -[ ring, 0 ]-> bell : BELL
where
  simulator sim := skip

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- A proof resting on `sorry`: the composite's panel says so. -/
theorem ring_secure.holds : ring_secure.statement := by
  sorry

set_option acspec.showPanels true in
/--
info: claim ring_again    open
  [ bell : BELL ] -[ ring, 0 ]-> bell : BELL

  no theorem concluding the statement is in scope here

  security      D ↦ 0
  availability  D ↦ 0
  simulator     ring_again.sim
-/
#guard_msgs in
claim ring_again : [ bell : BELL ] -[ ring, 0 ]-> bell : BELL
where
  simulator sim := skip

/-- A proof needing a hypothesis: the panels say what it needs. -/
theorem ring_again.holds (h : ring_again.statement) : ring_again.statement := h

protocol twice := ring_secure ; ring_again

set_option acspec.showPanels true in
/--
info: claim twice_secure    open · composite
  [ bell : BELL ] -[ twice ]-> bell : BELL

  pipeline  ring_secure ; ring_again
  its steps:
    ring_secure  sorry
    ring_again  proved

  security      D ↦ 0 + 0
  availability  D ↦ 0 + 0
  simulator     ring_again.sim ; ring_secure.sim
-/
#guard_msgs in
claim twice_secure : [ bell : BELL ] -[ twice ]-> bell : BELL

-- #region panel
assumption same_bell : eps := BELL ~[eps] BELL

set_option acspec.showPanels true in
/--
info: claim ring_eps    open
  [ bell : BELL ] -[ ring, eps via rho ]-> bell : BELL

  no theorem concluding the statement is in scope here

  security      D ↦ eps (D ↩ ring_eps.rho)
  availability  D ↦ 0
  simulator     ring_eps.sim
-/
#guard_msgs in
claim ring_eps : [ bell : BELL ] -[ ring, eps via rho ]-> bell : BELL
where
  simulator sim := skip
  reduction rho to [ game : BELL ] :=
    on out.bell.A.Ring =>
      game.A.Ring
      reply out.bell.A.Rung
    on out.bell.B.Ring =>
      game.B.Ring
      reply out.bell.B.Rung
    on out.E.Count =>
      n <- game.E.Count
      reply out.E.Rang n
-- #endregion

/--
info: budget of twice_secure
  steps
    ring_secure   exact      sorry    ring_secure.holds
    ring_again    exact      proved   ring_again.holds
                                      needs ring_again.statement
  total
    security      D ↦ 0 + 0
    availability  D ↦ 0 + 0
  no assumption over 2 steps; 1 of 2 proved; 1 side condition
-/
#guard_msgs in
#budget twice_secure

/-- info: strength of ring_eps
  no cost model: no assumption of the claim is discharged in one -/
#guard_msgs in
#strength ring_eps

-- #region strength
/--
info: strength of ring_eps
  in queries
    security      b ↦ ?f_eps b
    availability  b ↦ 0
    owed          ?bound_eps : ErrBound queries eps ?f_eps
-/
#guard_msgs in
#strength ring_eps in queries

/-- The ring claim, in queries. -/
strength ring_eps in queries

/-- info: some (The ring claim, in queries.) -/
#guard_msgs in
#eval show Lean.Elab.Command.CommandElabM _ from do
  Lean.logInfo m!"{(← Lean.findDocString? (← Lean.getEnv) ``ring_eps.strength).map (·.trimAscii.toString)}"

/--
info: ACLangTest.Editor.ring_eps.strength (claim : ring_eps.statement) (f_eps : queries.Budget → ℝ)
  (bound_eps : ErrBound queries eps f_eps) (b : queries.Budget) :
  AC.ConstructsAgainst (queries.cls b) (queries.cls b) BELL ring BELL (quiet.comp ring_eps.zeta) quiet
    (ring_eps.sim.comp
      (AC.Converter.relay { f := id, hIn := ring_secure.statement._proof_1, hOut := ring_secure.statement._proof_2 }))
    (fun x => 0) fun x => f_eps (1 * (1 * 1) * b)
-/
#guard_msgs in
#check ring_eps.strength

/-- A bound on `eps`, as the core states one: `BELL` secure as its own ideal, against
distinguishers asking at most `q` questions. -/
@[discharges same_bell] theorem same_bell_queries :
    ∀ q, AC.Secure (queries.cls q) BELL (AC.Converter.id _) BELL (AC.Converter.id _)
      fun _ => (q : ℝ) / 2 ^ 128 :=
  fun q => secure_id_iff.2 fun D _ => by simp; positivity

/--
info: strength of ring_eps
  in queries
    security      b ↦ ↑b / 2 ^ 128
    availability  b ↦ 0
    at b = 2 ^ 64: security 2^-64 (64 bits), availability 0: perfect, in floating point
-/
#guard_msgs in
#strength ring_eps in queries at b := 2 ^ 64
-- #endregion

-- #region budget
/-- `BELL` is as far from itself as anything is: nowhere, against every distinguisher. -/
@[discharges same_bell] theorem same_bell_perfect :
    AC.Secure Set.univ BELL (AC.Converter.id _) BELL (AC.Converter.id _) fun _ => 0 :=
  secure_id_iff.2 fun D _ => by simp

/--
info: budget of ring_eps
  steps
    ring_eps   D ↦ eps (D ↩ ring_eps.rho)   [lifts same_bell]   open
  total
    security      D ↦ eps (D ↩ ring_eps.rho)
    availability  D ↦ 0
  1 assumption over 1 step; 0 of 1 proved; no side condition
  assumptions
    same_bell   eps   this file   discharged by same_bell_perfect, discharged by same_bell_queries
-/
#guard_msgs in
#budget ring_eps
-- #endregion

/--
info: strength of ring_eps
  in CostModel.trivial
    security      b ↦ 0
    availability  b ↦ 0
    at b = (): security 0: perfect, availability 0: perfect, in floating point
-/
#guard_msgs in
#strength ring_eps in CostModel.trivial at b := ()

/--
info: strength of twice_secure
  in CostModel.trivial
    security      b ↦ 0
    availability  b ↦ 0
-/
#guard_msgs in
#strength twice_secure in CostModel.trivial

-- #region queries
/-- Each generated converter's questions are certified: the reduction asks one per question. -/
example : ring_eps.rho.AsksPer 1 := ring_eps.rho.asks

protocol thrice := ring_eps ; ring_again
claim thrice_secure : [ bell : BELL ] -[ thrice ]-> bell : BELL

/--
info: strength of thrice_secure
  in CostModel.trivial
    security      b ↦ 0
    availability  b ↦ 0
  in queries
    security      b ↦ ↑b / 2 ^ 128
    availability  b ↦ 0
-/
#guard_msgs in
#strength thrice_secure

strength thrice_secure in queries
-- #endregion

/-- info: 'ACLangTest.Editor.thrice_secure.strength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thrice_secure.strength

/-- error: `n` is neither the budget `b`, a parameter of the claim, nor a constant -/
#guard_msgs in
#strength ring_eps at n := 3

/-- error: `nope` is not an assumption -/
#guard_msgs in
@[discharges nope] theorem not_one : True := trivial

/--
error: a discharge of `same_bell` concludes `AC.Secure 𝒟 X (AC.Converter.id _) Y (AC.Converter.id _) ε`: its two resources, with nothing to build and nothing to simulate
-/
#guard_msgs in
@[discharges same_bell] theorem same_bell_zero (D) : eps D = 0 := by
  unfold eps; simp [AC.dist]

/-- A theorem that is not a security statement is never declared by the language. -/
theorem not_security : True := trivial

/--
error: internal error: `ACLangTest.Editor.not_security` is not one of the core's security statements (`AC.Secure`, `AC.Available`, `AC.ConstructsAgainst`, `AC.Constructs`, `AC.AdvConstructsAgainst`, `AC.AdvConstructs`, `AC.UCAdaptiveConstructs`), and ac-lang states security no other way
-/
#guard_msgs in
run_meta ACLang.Elab.checkSecurity ``not_security

run_meta ACLang.Elab.checkSecurity ``thrice_secure.strength

protocol ringC where
  assumes bell : BELL
  builds  bell : BELL
  converter alice at A :=
    on out.Ring =>
      bell.Ring
      reply out.Rung
    corrupted: active
  converter bob at B :=
    on out.Ring =>
      bell.Ring
      reply out.Rung

set_option acspec.showPanels true in
/--
info: claim ringC_adaptive    open
  [ bell : BELL ] -[ ringC, 0 ]-> bell : BELL against adaptive { {}, {A} }

  no theorem concluding the statement is in scope here

  security      X D ↦ 0
  availability  X D ↦ 0
  simulator     X ↦ ringC_adaptive.sim X
-/
#guard_msgs in
claim ringC_adaptive : [ bell : BELL ] -[ ringC, 0 ]-> bell : BELL
  against adaptive { {}, {A} }
where
  simulator sim for X := skip

/--
info: strength of ringC_adaptive
  in CostModel.trivial
    security      X ↦ b ↦ 0
    availability  X ↦ b ↦ 0
-/
#guard_msgs in
#strength ringC_adaptive in CostModel.trivial

strength ringC_adaptive in CostModel.trivial

run_meta ACLang.Elab.checkSecurity ``ringC_adaptive.strength

set_option acspec.showPanels false in
/--
info: noncomputable def quiet.init :
    ACLang.Eff (ACLang.CIface.empty (C := ACLangTest.KlPMF))
      (ACLang.Vals ([] : List (ACLang.RegTy ACLangTest.KlPMF))) :=
  do
  pure ()

noncomputable def quiet.handler :
    ACLang.CIface.Handler (C := ACLangTest.KlPMF) (_root_.ACLangTest.Editor.BELL.E)
      (ACLang.CIface.empty (C := ACLangTest.KlPMF)) [] :=
  fun j q v =>
  match j, q, v with
  | j, _, _ => nomatch j

noncomputable def quiet :
    AC.Converter (C := ACLangTest.KlPMF) (_root_.ACLangTest.Editor.BELL.E).iface
      (ACLang.CIface.empty (C := ACLangTest.KlPMF)).iface :=
  ACLang.CIface.Handler.conv (_root_.ACLangTest.Editor.quiet.init)
    (_root_.ACLangTest.Editor.quiet.handler)
-/
#guard_msgs in
#generated quiet

end ACLangTest.Editor
