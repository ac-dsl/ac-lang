/-
# Pipelines are proved by construction

Claims composed in sequence, on part of a bundle, and side by side: each composite's statement is
derived and its proof generated, from the steps' claims alone.
-/
import ACLangTest.Lang.Protocol

open AcSpec ACLang

noncomputable section

namespace ACLangTest.Protocol

model ACLangTest.KlPMF

variable (M : Type)

-- A second step: the box, passed through.
protocol pass where
  assumes box : BOX M
  builds  box : BOX M
  converter alice at A :=
    on out.Send m =>
      box.Send m
      reply out.Sent
  converter bob at B :=
    on out.Receive =>
      x <- box.Receive
      reply out.Got x

claim pass_secure : [ box : BOX M ] -[ pass, 0 ]-> box : BOX M
where
  simulator sim :=
    on out.box.Count =>
      n <- box.Count
      reply out.box.Seen n

-- #region pipelines
protocol twice := relay_secure ; pass_secure

claim twice_secure : [ wire : WIRE M ] -[ twice ]-> box : BOX M
-- #endregion

/-- The composite is proved from its steps. -/
example (h₁ : relay_secure.statement M) (h₂ : pass_secure.statement M) :
    twice_secure.statement M :=
  twice_secure.proof M h₁ h₂

protocol framed := relay_secure on wire

claim framed_secure : [ wire : WIRE M, other : WIRE M ] -[ framed ]-> [ box : BOX M, other : WIRE M ]

protocol both := relay_secure || relay_secure

claim both_secure : [ w₁ : WIRE M, w₂ : WIRE M ] -[ both ]-> [ b₁ : BOX M, b₂ : BOX M ]

variable (n : ℕ)

-- #region power
-- The relay, `n` times side by side, then each box passed through.
protocol many := relay_secure ^ n ; pass_secure ^ n

claim many_secure : [ wires : [ wire : WIRE M ] ^ n ] -[ many ]-> boxes : [ box : BOX M ] ^ n
-- #endregion

example (h₁ : relay_secure.statement M) (h₂ : pass_secure.statement M) :
    many_secure.statement M n :=
  many_secure.proof M n h₁ h₂

/-! A pipeline claim is a step like any other (F3): its statement spells its blocker with the atom
`c.zeta`, so `‖`, `^` and `;` after it declare, as they do after a plain claim. -/

protocol twice_both := twice_secure || twice_secure

claim twice_both_secure : [ w₁ : WIRE M, w₂ : WIRE M ] -[ twice_both ]-> [ b₁ : BOX M, b₂ : BOX M ]

example (h₁ : relay_secure.statement M) (h₂ : pass_secure.statement M) :
    twice_both_secure.statement M :=
  twice_both_secure.proof M (twice_secure.proof M h₁ h₂)

protocol twice_pow := twice_secure ^ n

claim twice_pow_secure : [ ws : [ wire : WIRE M ] ^ n ] -[ twice_pow ]-> bs : [ box : BOX M ] ^ n

protocol passes := pass_secure || pass_secure

claim passes_secure : [ b₁ : BOX M, b₂ : BOX M ] -[ passes ]-> [ c₁ : BOX M, c₂ : BOX M ]

-- `(a ‖ b) ; c`: a `‖` claim followed by a step
protocol both_then_passes := both_secure ; passes_secure

claim both_then_passes_secure : [ w₁ : WIRE M, w₂ : WIRE M ] -[ both_then_passes ]-> [ c₁ : BOX M, c₂ : BOX M ]

example (h₁ : relay_secure.statement M) (h₂ : pass_secure.statement M) :
    both_then_passes_secure.statement M :=
  both_then_passes_secure.proof M (both_secure.proof M h₁) (passes_secure.proof M h₂)


end ACLangTest.Protocol

end
