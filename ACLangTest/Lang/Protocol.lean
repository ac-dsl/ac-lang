/-
# Protocols elaborate

A protocol is one converter, from the honest faces of what it assumes to the honest face of what it
builds, each party's handlers answering that party's questions.
-/
import ACLang
import ACLangTest.Model.KlPMF

open AcSpec ACLang ACLangTest.KlPMF

noncomputable section

namespace ACLangTest.Protocol

model ACLangTest.KlPMF

variable (M : Type)

-- #region wire
resource WIRE (T : Type) where
  interface A : Put T => Done
  interface B : Take => Got (Option T)
  interface E
    Read     => Wire (List T)
    Inject T => Done
  state wire  : List T := []
  state inbox : List T := []
  rule put:    on A.Put x do wire := wire push x
                             reply A.Done
  rule read:   on E.Read do reply E.Wire wire
  rule inject: on E.Inject x do inbox := inbox push x
                                reply E.Done
  rule take:
    on B.Take
    do when inbox is empty: reply B.Got none
       let x := inbox head
       inbox := inbox tail
       reply B.Got (some x)
-- #endregion

resource BOX (T : Type) where
  interface A : Send T => Sent
  interface B : Receive => Got (Option T)
  interface E : Count => Seen Nat
  state sent : List T := []
  rule send: on A.Send m do sent := sent push m
                            reply A.Sent
  rule receive: on B.Receive do reply B.Got (sent at 0)
  rule count: on E.Count do reply E.Seen (sent length)

-- #region relay
protocol relay where
  assumes wire : WIRE M
  builds  box  : BOX M

  converter alice at A :=
    on out.Send m =>
      wire.Put m
      reply out.Sent

  converter bob at B :=
    state got : Nat := 0
    on out.Receive =>
      x <- wire.Take
      got := got + 1
      reply out.Got x
-- #endregion

-- #region blocking
-- Nobody attacking: each `Flush` carries the next item on the wire to Bob.
blocking flush (T : Type) for E of WIRE T :=
  interface out : Flush => Done
  state n : Nat := 0
  on out.Flush =>
    w <- E.Read
    let p := w at n
    when p is none: reply out.Done
    E.Inject (p value)
    n := n + 1
    reply out.Done

-- Nobody attacking: nobody counts.
blocking idle (T : Type) for E of BOX T := skip
-- #endregion

-- #region keyblock
-- A key nobody attacks: no adversarial face, so `KEYT.skip` blocks it, generated.
resource KEYT (K : Type) where
  interface A : Read => Value K
  state k : K <-$ uniform K
  rule read: on A.Read do reply A.Value k

example (K : Type) [Fintype K] [Nonempty K] := KEYT.skip K

-- A blocking declared for it replaces it, and needs, as `KEYT` does, `Fintype K` and `Nonempty K`.
blocking still (K : Type) for E of KEYT K := skip
-- #endregion

example (K : Type) [Fintype K] [Nonempty K] := still K

-- #region claim
claim relay_secure : [ wire : WIRE M ] -[ relay, 0 ]-> box : BOX M
where
  simulator sim :=
    on out.wire.Read =>
      _ <- box.Count
      reply out.wire.Wire []
    on out.wire.Inject _ =>
      reply out.wire.Done

/-- The claim is a statement of the core. -/
example : Prop := relay_secure.statement M
-- #endregion

-- An assumption, and an error through a reduction to it.
-- #region eps
assumption same_box : eps := BOX M ~[eps] BOX M

claim relay_eps : [ wire : WIRE M ] -[ relay, eps via rho ]-> box : BOX M
where
  simulator sim :=
    on out.wire.Read =>
      _ <- box.Count
      reply out.wire.Wire []
    on out.wire.Inject _ =>
      reply out.wire.Done
  reduction rho to [ game : BOX M ] :=
    on out.box.Send m =>
      _ <- game.Send m
      reply out.box.Sent
    on out.box.Receive =>
      x <- game.Receive
      reply out.box.Got x
    on out.wire.Read => reply out.wire.Wire []
    on out.wire.Inject _ => reply out.wire.Done
-- #endregion

example : Prop := relay_eps.statement M

-- A simulator with a resource of its own: it plays a wire of its own to the adversary.
claim relay_own : [ wire : WIRE M ] -[ relay, 0 ]-> box : BOX M
where
  simulator sim uses [ mine : WIRE M ] :=
    on out.wire.Read =>
      w <- mine.Read
      reply out.wire.Wire w
    on out.wire.Inject x =>
      mine.Inject x
      reply out.wire.Done

example : Prop := relay_own.statement M

-- The same relay, its parties corruptible.
-- #region corruptible
protocol relayC where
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
-- #endregion

/-- The corruptible protocol is a converter of the core: honest ports and corruption ports outside,
the parties' adversary faces beside them. -/
example := relayC.corruptible M

example : relayC.label M (.inr (.inl ())) = some "A" := rfl

/-- The protocol is a converter of the core, from the wire's honest face to the box's. -/
example : AC.Converter (C := ACLangTest.KlPMF) (WIRE.H M).iface (BOX.H M).iface := relay M

/-! ## Systems -/

-- #region system
-- The relay, run on its wire: a resource in its own right, Eve at the wire.
resource RELAYED := relay on [ wire : WIRE M ]
-- #endregion

/-- A system has the faces of what its protocol builds, and its components' adversarial faces. -/
example : AC.Converter (C := ACLangTest.KlPMF) AC.Interface.empty
    ((BOX.H M).iface ⊕ᵢ (WIRE.E M).iface) := RELAYED M

-- A system is assumed like any resource: here, forwarded.
protocol forward where
  assumes run : RELAYED
  builds  box : BOX M

  converter alice at A :=
    on out.Send m =>
      run.Send m
      reply out.Sent

  converter bob at B :=
    on out.Receive =>
      x <- run.Receive
      reply out.Got x

resource FORWARDED := forward on [ run : RELAYED ]

-- Compared in an assumption, like any resource.
assumption relayed_box : eps_r := RELAYED ~[eps_r] FORWARDED

example := forward M

-- Nobody attacking: each `Flush` carries the next item on the wire to Bob.
blocking flushR for E of RELAYED :=
  interface out : Flush => Done
  state n : Nat := 0
  on out.Flush =>
    w <- E.wire.Read
    let p := w at n
    when p is none: reply out.Done
    E.wire.Inject (p value)
    n := n + 1
    reply out.Done

claim forward_secure : [ run : RELAYED ] -[ forward, 0 ]-> box : BOX M
where
  simulator sim :=
    on out.run.wire.Read =>
      _ <- box.Count
      reply out.run.wire.Wire []
    on out.run.wire.Inject _ =>
      reply out.run.wire.Done

example : Prop := forward_secure.statement M

-- #region adapter
-- A wire forwarded is a wire: the target's one benign question (`Flush`) is the component's, of the same
-- type, so the claim's adapter is a relay, which reads neither the question nor the answer.
protocol wfwd where
  assumes w : WIRE M
  builds  w2 : WIRE M

  converter alice at A :=
    on out.Put x =>
      w.Put x
      reply out.Done

  converter bob at B :=
    on out.Take =>
      v <- w.Take
      reply out.Got v

claim wfwd_secure : [ w : WIRE M ] -[ wfwd, 0 ]-> w2 : WIRE M
where
  simulator sim :=
    on out.w.Read =>
      v <- w2.Read
      reply out.w.Wire v
    on out.w.Inject x =>
      w2.Inject x
      reply out.w.Done

example : ∃ m, wfwd_secure.adapter M = AC.Converter.relay m := ⟨_, by rw [wfwd_secure.adapter]⟩
-- #endregion

end ACLangTest.Protocol

end
