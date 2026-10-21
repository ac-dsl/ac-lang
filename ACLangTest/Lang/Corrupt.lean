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

-- #region adaptive
claim relayC_adaptive : [ wire : WIRE M ] -[ relayC, 0 ]-> box : BOX M
  against adaptive { {}, {A}, {B} }
where
  simulator sim for X :=
    on out.alice.Leak => reply out.alice.Leak none
    on out.bob.Leak =>
      _ <- box.B.Leak
      when B ∉ X: reply out.bob.Leak none
      reply out.bob.Leak none
    on out.wire.A.Leak => reply out.wire.A.Leak []
    on out.wire.A.Put _ => reply out.wire.A.Put none
    on out.wire.B.Leak => reply out.wire.B.Leak []
    on out.wire.B.Take => reply out.wire.B.Take none
    on out.wire.Read => reply out.wire.Wire []
    on out.wire.Inject _ => reply out.wire.Done
-- #endregion

/-- The claim is a statement of the core: one construction per honest set. -/
example : Prop := relayC_adaptive.statement M

-- The ideal world written out, for each honest set: the box, its parties corruptible; a corrupted
-- Alice's sends go nowhere, and Eve learns how many were sent.
-- #region written
resource IDEALBOX (X : Set String) (T : Type) where
  interface A
    Send T => Sent
    Corrupt => Corrupted
  interface B
    Receive => Got (Option T)
    Corrupt => Corrupted
  interface E : Count => Seen Nat
  state sent : List T := []
  state bad : Bool := false
  rule send: on A.Send m requires not bad do
    sent := sent push m
    reply A.Sent
  rule sendBad: on A.Send _ do reply A.Sent
  rule corruptA: on A.Corrupt do
    bad := true
    reply A.Corrupted
  rule corruptB: on B.Corrupt do reply B.Corrupted
  rule receive: on B.Receive do reply B.Got (sent at 0)
  rule count: on E.Count do reply E.Seen (sent length)

blocking idleI (X : Set String) (T : Type) for E of IDEALBOX X T := skip

claim relayC_written : [ wire : WIRE M ] -[ relayC, 0 ]-> box : BOX M
  against adaptive { {}, {A}, {B} }
where
  ideal for X := IDEALBOX X M
  simulator sim for X :=
    on out.alice.Leak => reply out.alice.Leak none
    on out.bob.Leak => reply out.bob.Leak none
    on out.wire.A.Leak => reply out.wire.A.Leak []
    on out.wire.A.Put _ => reply out.wire.A.Put none
    on out.wire.B.Leak => reply out.wire.B.Leak []
    on out.wire.B.Take => reply out.wire.B.Take none
    on out.wire.Read =>
      _ <- box.Count
      reply out.wire.Wire []
    on out.wire.Inject _ => reply out.wire.Done
-- #endregion

example : Prop := relayC_written.statement M

-- Alice corrupted in her own way: the adversary may steal her key, and her sends go nowhere.
-- #region custom
protocol relayK where
  assumes wire : WIRE M
  builds  box  : BOX M

  converter alice at A :=
    state key : Nat := 7
    on out.Send m =>
      wire.Put m
      reply out.Sent
    corrupted:
      interface E : Steal => Got Nat
      on E.Steal => reply E.Got key
      on out.Send _ => reply out.Sent

  converter bob at B :=
    on out.Receive =>
      x <- wire.Take
      reply out.Got x
    corrupted: passive
-- #endregion

example := relayK.corruptible M

unseal relayK.alice.corrupted.handler relayK.alice.adv.handler in
/-- Once Alice is corrupted, stealing gets her key. -/
example (hist) : ACLang.CIface.Handler.custom (Adv := relayK.alice.E) (fun _ => 0) 1
    (relayK.alice.handler M) (relayK.alice.corrupted.handler M) (relayK.alice.adv.handler M)
      (.inr .Steal) () ((7, ()), true, hist, ()) = pure (7, ((7, ()), true, hist, ())) := rfl

/-- error: `ACLangTest.Protocol.relayK.alice` is corrupted in its own way, so what the ideal world reveals is not derived: write it, `ideal for X := …` -/
#guard_msgs (error) in
claim relayK_derived : [ wire : WIRE M ] -[ relayK, 0 ]-> box : BOX M
  against adaptive { {}, {A}, {B} }
where
  simulator sim for X := skip

claim relayK_adaptive : [ wire : WIRE M ] -[ relayK, 0 ]-> box : BOX M
  against adaptive { {}, {A}, {B} }
where
  ideal for X := IDEALBOX X M
  simulator sim for X :=
    on out.alice.Steal => reply out.alice.Got 0
    on out.bob.Leak => reply out.bob.Leak none
    on out.wire.A.Leak => reply out.wire.A.Leak []
    on out.wire.A.Put _ => reply out.wire.A.Put none
    on out.wire.B.Leak => reply out.wire.B.Leak []
    on out.wire.B.Take => reply out.wire.B.Take none
    on out.wire.Read => reply out.wire.Wire []
    on out.wire.Inject _ => reply out.wire.Done

example : Prop := relayK_adaptive.statement M

-- An adaptive claim's error, through a reduction for each honest set: it sees the corruption
-- ports and the adversary faces.

claim relayC_eps : [ wire : WIRE M ] -[ relayC, eps via rho ]-> box : BOX M
  against adaptive { {}, {A}, {B} }
where
  simulator sim for X := skip
  reduction rho to [ game : BOX M ] :=
    on out.box.Send m =>
      _ <- game.Send m
      reply out.box.Sent
    on out.box.Receive =>
      x <- game.Receive
      reply out.box.Got x
    on out.A.Corrupt => reply out.A.Corrupted
    on out.B.Corrupt => reply out.B.Corrupted
    on out.alice.Leak => reply out.alice.Leak none
    on out.bob.Leak =>
      when B ∉ X: reply out.bob.Leak none
      reply out.bob.Leak none
    on out.wire.A.Leak => reply out.wire.A.Leak []
    on out.wire.A.Put _ => reply out.wire.A.Put none
    on out.wire.B.Leak => reply out.wire.B.Leak []
    on out.wire.B.Take => reply out.wire.B.Take none
    on out.wire.Read => reply out.wire.Wire []
    on out.wire.Inject _ => reply out.wire.Done

example : Prop := relayC_eps.statement M

-- Adaptive claims compose side by side, and beside an untouched resource: parties of the same name
-- are the same party, and the adversary structures intersect.
protocol bothC := relayC_adaptive || relayC_adaptive

claim bothC_secure : [ w₁ : WIRE M, w₂ : WIRE M ] -[ bothC ]-> [ b₁ : BOX M, b₂ : BOX M ]

example (h : relayC_adaptive.statement M) : bothC_secure.statement M := bothC_secure.proof M h

protocol framedC := relayC_adaptive on wire

claim framedC_secure :
  [ wire : WIRE M, other : WIRE M ] -[ framedC ]-> [ box : BOX M, other : WIRE M ]

-- A second step, its parties corruptible alike: claims against adaptive corruption compose in
-- sequence, the first one's ideal world the second one's assumption.
protocol passC where
  assumes box : BOX M
  builds  box : BOX M
  converter alice at A :=
    on out.Send m =>
      box.Send m
      reply out.Sent
    corrupted: active
  converter bob at B :=
    on out.Receive =>
      x <- box.Receive
      reply out.Got x
    corrupted: passive

claim passC_adaptive : [ box : BOX M ] -[ passC, 0 ]-> box : BOX M
  against adaptive { {A}, {B} }
where
  simulator sim for X := skip

protocol twiceC := relayC_adaptive ; passC_adaptive

claim twiceC_secure : [ wire : WIRE M ] -[ twiceC ]-> box : BOX M

example (h₁ : relayC_adaptive.statement M) (h₂ : passC_adaptive.statement M) :
    twiceC_secure.statement M :=
  twiceC_secure.proof M h₁ h₂

-- The programmed reading: an actively corrupted party's answers chosen by the adversary instead of
-- `default`. Every claim against adaptive corruption holds in it too, proved by construction.
example (h : relayC_adaptive.statement M) := relayC_adaptive.programmed M h

-- A party nobody corrupts, beside one corrupted actively.
protocol oneC where
  assumes box : BOX M
  builds  box : BOX M
  converter alice at A :=
    on out.Send m =>
      box.Send m
      reply out.Sent
    corrupted: active
  converter bob at B :=
    on out.Receive =>
      x <- box.Receive
      reply out.Got x

claim oneC_adaptive : [ box : BOX M ] -[ oneC, 0 ]-> box : BOX M
  against adaptive { {A} }
where
  simulator sim for X := skip

example (h : oneC_adaptive.statement M) := oneC_adaptive.programmed M h


-- A party corruptible differently on the two sides of a joint does not compose.
protocol passP where
  assumes box : BOX M
  builds  box : BOX M
  converter alice at A :=
    on out.Send m =>
      box.Send m
      reply out.Sent
    corrupted: passive
  converter bob at B :=
    on out.Receive =>
      x <- box.Receive
      reply out.Got x
    corrupted: passive

claim passP_adaptive : [ box : BOX M ] -[ passP, 0 ]-> box : BOX M
  against adaptive { {A}, {B} }
where
  simulator sim for X := skip

protocol twiceP := relayC_adaptive ; passP_adaptive

/--
error: S10: `A` is corrupted actively by `ACLangTest.Protocol.relayC` but passively by `ACLangTest.Protocol.passP`
-/
#guard_msgs in
claim twiceP_secure : [ wire : WIRE M ] -[ twiceP ]-> box : BOX M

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
