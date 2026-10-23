/-
# Bits under a conjecture

A computational assumption has no true bound in a cost model that cannot measure time; its bound is
a *defined* quantity — here `lamp_best q`, the best advantage within `q` — and a number needs an
estimate of it. `#strength … at` fixes a constant like a parameter; `@[conjecture]` declares an
estimate, and `#strength … at` evaluates with it in place and says so. The theorem `c.strength`
keeps the quantity.
-/
import ACLang
import ACLangTest.Model.KlPMF

open AcSpec ACLang

noncomputable section

namespace ACLangTest.Conjecture

model ACLangTest.KlPMF

resource LAMP where
  -- A lamp anyone can switch; Eve sees whether it is on.
  interface A : Switch => Done
  interface E : Look => Seen Bool
  state on : Bool := false
  rule switch: on A.Switch do on := !on
                              reply A.Done
  rule look: on E.Look do reply E.Seen on

blocking dark for E of LAMP := skip

protocol pass where
  assumes lamp : LAMP
  builds  lamp : LAMP
  converter alice at A :=
    on out.Switch =>
      lamp.Switch
      reply out.Done

assumption same_lamp : eps := LAMP ~[eps] LAMP

claim pass_eps : [ lamp : LAMP ] -[ pass, eps via rho ]-> lamp : LAMP
where
  simulator sim := skip
  reduction rho to [ game : LAMP ] :=
    on out.lamp.A.Switch =>
      game.A.Switch
      reply out.lamp.A.Done
    on out.E.Look =>
      s <- game.E.Look
      reply out.E.Seen s

-- #region conjecture
/-- The best advantage against `same_lamp` within `q` questions: defined, not computed. -/
def lamp_best (q : ℕ) : ℝ := sSup {x | ∃ D ∈ queries.cls q, x = eps D}

/-- `eps` within the square root of its best advantage (it is `0`: any bound holds). -/
@[discharges same_lamp] theorem same_lamp_best :
    ∀ q, AC.Secure (queries.cls q) LAMP (AC.Converter.id _) LAMP (AC.Converter.id _)
      fun _ => Real.sqrt (lamp_best q) :=
  fun _ => secure_id_iff.2 fun D _ => by simp [Real.sqrt_nonneg]

/--
info: strength of pass_eps
  in queries
    security      b ↦ √(lamp_best b)
    availability  b ↦ 0
    at b = 2 ^ 64: security not a number: fix the budget `b` and every parameter the bound depends on, availability 0: perfect, in floating point
-/
#guard_msgs in
#strength pass_eps in queries at b := 2 ^ 64

-- A constant is fixed like a parameter: each application of it, by the value.
/--
info: strength of pass_eps
  in queries
    security      b ↦ √(lamp_best b)
    availability  b ↦ 0
    at b = 2 ^ 64, lamp_best = 2 ^ (-128): security 2^-64 (64 bits), availability 0: perfect, in floating point
-/
#guard_msgs in
#strength pass_eps in queries at b := 2 ^ 64, lamp_best := 2 ^ (-128 : ℤ)

/-- The best attack known on a 256-bit secret, with `q` tries: `q² / 2^256`. -/
@[conjecture lamp_best] def lamp_guess (q : ℕ) : ℝ := (q : ℝ) ^ 2 / 2 ^ 256

/--
info: strength of pass_eps
  in queries
    security      b ↦ √(lamp_best b)
    availability  b ↦ 0
    under conjecture lamp_best by lamp_guess: the best attack known, not a theorem (the cost model does not measure time)
    at b = 2 ^ 64: security 2^-64 (64 bits), availability 0: perfect, in floating point
-/
#guard_msgs in
#strength pass_eps in queries at b := 2 ^ 64
-- #endregion

/-- error: `ACLangTest.Conjecture.lamp_none` is not a function into `ℝ` -/
#guard_msgs in
@[conjecture lamp_best] def lamp_none (q : ℕ) : ℕ := q

/-- error: `ACLangTest.Conjecture.lamp_thm` is not a definition: an estimate is a function -/
#guard_msgs in
@[conjecture lamp_best] theorem lamp_thm : True := trivial

-- A discharge of an assumption with parameters: the check finds them by unification.
resource BOX (T : Type) where
  interface A : Put T => Done
  interface E : Peek => Seen Bool
  state full : Bool := false
  rule put: on A.Put _ do full := true
                          reply A.Done
  rule peek: on E.Peek do reply E.Seen full

variable (U : Type) in
assumption same_box : eps_box := BOX U ~[eps_box] BOX U

@[discharges same_box] theorem same_box_perfect (T : Type) :
    AC.Secure Set.univ (BOX T) (AC.Converter.id _) (BOX T) (AC.Converter.id _) fun _ => 0 :=
  secure_id_iff.2 fun D _ => by simp

end ACLangTest.Conjecture
