/-
# A parameter named like a scheme's type is the resource's own

Under `scheme Sig`, `M` is a type in scope, a section variable. A resource that has a parameter
`(M : Type)` of its own does not use that variable, and a reference to it (in a protocol, in a claim)
applies its own parameter once, not the section's `M` and then its own.
-/
import ACLang
import ACLangTest.Model.KlPMF

open AcSpec ACLang ACLangTest.KlPMF

noncomputable section

namespace ACLangTest.Names

model ACLangTest.KlPMF

scheme Sig where
  types M PK SK S, and a hash from D to R
  keygen : random (PK × SK)
  sign   : PK -> SK -> M -> random S, asking hash : D => R
  verify : PK -> M -> S -> Bool, asking hash : D => R

resource BOX (M : Type) where
  interface A : Put M => Done
  interface B : Take => Got (Option M)
  state m : Option M := none
  rule put:  on A.Put x do m := some x
                           reply A.Done
  rule take: on B.Take do reply B.Got m

protocol pass where
  assumes b : BOX M
  builds  out : BOX M
  converter alice at A :=
    on out.Put x =>
      b.Put x
      reply out.Done
  converter bob at B :=
    on out.Take =>
      v <- b.Take
      reply out.Got v

claim pass_secure : [ b : BOX M ] -[ pass, 0 ]-> out : BOX M
where
  simulator sim := skip

end ACLangTest.Names
