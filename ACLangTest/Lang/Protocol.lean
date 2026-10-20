/-
# Protocols elaborate

A protocol is one converter, from the honest faces of what it assumes to the honest face of what it
builds, each party's handlers answering that party's questions.
-/
import ACLang
import ACLangTest.Model.KlPMFEff

open AcSpec ACLang ACLangTest.KlPMF

noncomputable section

namespace ACLangTest.Protocol

model ACLangTest.KlPMF

variable (M : Type)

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

resource BOX (T : Type) where
  interface A : Send T => Sent
  interface B : Receive => Got (Option T)
  interface E : Count => Seen Nat
  state sent : List T := []
  rule send: on A.Send m do sent := sent push m
                            reply A.Sent
  rule receive: on B.Receive do reply B.Got (sent at 0)
  rule count: on E.Count do reply E.Seen (sent length)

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

-- An assumption, and an error through a reduction to it.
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

example : Prop := relay_eps.statement M

-- The same relay, its parties corruptible.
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

/-- The corruptible protocol is a converter of the core: honest ports and corruption ports outside,
the parties' adversary faces beside them. -/
example := relayC.corruptible M

example : relayC.label M (.inr (.inl ())) = some "A" := rfl

/-- The protocol is a converter of the core, from the wire's honest face to the box's. -/
example : AC.Converter (C := ACLangTest.KlPMF) (WIRE.H M).iface (BOX.H M).iface := relay M

end ACLangTest.Protocol

end
