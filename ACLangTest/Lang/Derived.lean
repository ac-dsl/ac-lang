/-
# A protocol over a derived resource

`resource N := B with …` has `B`'s faces: the same ports. A protocol that assumes or builds `N` names
them by `B`'s tags (it used to name `N.A.Tag.Send`, which does not exist).
-/
import ACLang
import ACLangTest.Model.KlPMF

open AcSpec ACLang ACLangTest.KlPMF

noncomputable section

namespace ACLangTest.Derived

model ACLangTest.KlPMF

resource BOX where
  interface A : Send Nat => Sent
  interface B : Receive => Got (Option Nat)
  state sent : List Nat := []
  rule send: on A.Send m do sent := sent push m
                            reply A.Sent
  rule receive: on B.Receive do reply B.Got (sent at 0)

resource DEAF := BOX with
  rule receive: on B.Receive do reply B.Got none

protocol keep where
  assumes box : DEAF
  builds  box : DEAF
  converter alice at A :=
    on out.Send m =>
      box.Send m
      reply out.Sent
  converter bob at B :=
    on out.Receive =>
      x <- box.Receive
      reply out.Got x

end ACLangTest.Derived
