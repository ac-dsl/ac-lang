/-
# A specification is written once, for every model

The model is a variable: the resource elaborates over any model that can hold what it holds, and
its instance arguments say exactly what that is.
-/
import ACLang

open AcSpec ACLang CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace ACLangTest.AnyModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [AC.Model C]
  [Classical C]

model C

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

/-- In any model that can hold the wire's values, it is a system of the core. -/
example (T : Type) [CanHold C (List T)] [CanHold C T] [CanHold C (Option T)] [CanHold C Unit] :
    AC.Converter AC.Interface.empty ((WIRE.H (C := C) T).iface ⊕ᵢ (WIRE.E T).iface) := WIRE T

end ACLangTest.AnyModel

end
