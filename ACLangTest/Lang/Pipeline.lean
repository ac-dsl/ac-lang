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

protocol twice := relay_secure ; pass_secure

claim twice_secure : [ wire : WIRE M ] -[ twice ]-> box : BOX M

/-- The composite is proved from its steps. -/
example (h₁ : relay_secure.statement M) (h₂ : pass_secure.statement M) :
    twice_secure.statement M :=
  twice_secure.proof M h₁ h₂

protocol framed := relay_secure on wire

claim framed_secure : [ wire : WIRE M, other : WIRE M ] -[ framed ]-> [ box : BOX M, other : WIRE M ]

protocol both := relay_secure || relay_secure

claim both_secure : [ w₁ : WIRE M, w₂ : WIRE M ] -[ both ]-> [ b₁ : BOX M, b₂ : BOX M ]

end ACLangTest.Protocol

end
