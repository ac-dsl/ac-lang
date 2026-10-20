/-
# Adaptive corruption

A protocol with corruptible parties, claimed against an adaptive, a static and a UC adversary: each
elaborates to the core's statement, the ideal world for each honest set derived.
-/
import ACLangTest.Lang.Protocol

open AcSpec ACLang

noncomputable section

namespace ACLangTest.Protocol

model ACLangTest.KlPMF

variable (M : Type)

claim relayC_adaptive : [ wire : WIRE M ] -[ relayC, 0 ]-> box : BOX M
  against adaptive { {}, {A}, {B} }
where
  simulator sim for X :=
    on out.A.Leak => reply out.A.Leak none
    on out.A.Put _ => reply out.A.Put none
    on out.B.Leak =>
      _ <- box.B.Leak
      when B ∉ X: reply out.B.Leak none
      reply out.B.Leak none
    on out.B.Take => reply out.B.Take none
    on out.wire.Read => reply out.wire.Wire []
    on out.wire.Inject _ => reply out.wire.Done

/-- The claim is a statement of the core: one construction per honest set. -/
example : Prop := relayC_adaptive.statement M

claim relayC_static : [ wire : WIRE M ] -[ relayC, 0 ]-> box : BOX M
  against static { {A} }
where
  simulator sim for X := skip

claim relayC_uc : [ wire : WIRE M ] -[ relayC, 0 ]-> box : BOX M
  against uc { {}, {A} }
where
  simulator sim := skip

end ACLangTest.Protocol

end
