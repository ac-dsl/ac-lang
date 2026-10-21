/-
# Benchmark: the proofs the language generates

A protocol with an actively and a passively corruptible party, and a claim against adaptive
corruption over it. Elaborating them proves, by generated proofs, that the corruptible protocol
passes corruptions on, that its programmed reading is the default one with `π.takeover` on top, and
the claim's programmed reading. These are the proofs about generated terms that applications
pay for; the heartbeat counts are the benchmark.
-/
import ACLangTest.Lang.Protocol
import Mathlib.Util.CountHeartbeats

open AcSpec ACLang

noncomputable section

namespace ACLangTest.Bench.Protocol

model ACLangTest.KlPMF

variable (M : Type)

open ACLangTest.Protocol in
#count_heartbeats in
protocol relayB where
  assumes wire : WIRE M
  builds  box  : BOX M

  converter alice at A :=
    on out.Send m =>
      wire.Put m
      reply out.Sent
    corrupted: active

  converter bob at B :=
    on out.Receive =>
      x <- wire.Take
      reply out.Got x
    corrupted: passive

open ACLangTest.Protocol in
#count_heartbeats in
claim relayB_adaptive : [ wire : WIRE M ] -[ relayB, 0 ]-> box : BOX M
  against adaptive { {}, {A}, {B} }
where
  simulator sim for X := skip

end ACLangTest.Bench.Protocol

end
