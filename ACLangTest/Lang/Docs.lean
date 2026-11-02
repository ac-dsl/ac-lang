/-
# A docstring before a resource command

`resource N where`, `resource N := M with`, and `resource N := π on [ … ]` take a docstring, which is
the declaration's. (`strength` does too: `Editor.lean`.)
-/
import ACLang
import ACLangTest.Model.KlPMF

open AcSpec ACLang ACLangTest.KlPMF

noncomputable section

namespace ACLangTest.Docs

model ACLangTest.KlPMF

variable (M : Type)

/-- A wire. -/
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

/-- A box that never delivers. -/
resource DEAF := BOX with
  rule receive: on B.Receive do reply B.Got none

/-- The relay, run on its wire. -/
resource RELAYED := relay on [ wire : WIRE M ]

/-- info: [some (A wire.), some (A box that never delivers.), some (The relay, run on its wire.)] -/
#guard_msgs in
#eval show Lean.Elab.Command.CommandElabM _ from do
  let env ← Lean.getEnv
  Lean.logInfo m!"{[← Lean.findDocString? env ``WIRE, ← Lean.findDocString? env ``DEAF,
    ← Lean.findDocString? env ``RELAYED].map (·.map (·.trimAscii.toString))}"

end ACLangTest.Docs
