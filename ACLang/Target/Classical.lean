/-
# Which classical values a model can hold

A specification holds classical values — in its state, in its questions and answers — and draws
them. Which Lean types a model can hold is the model's business: the classical model holds every
type, the quantum model only finite ones. A model says it **once**, as an instance of `Classical`:
which types it can hold (`Can`, a proposition), the register for each, and the uniform draw for each
finite one.

Generated code and the language's data structures record only the proposition `CanHold C X`, never
a register: a proposition carries no data, so every register the language uses is the model's own
(`Classical.register`). That is what lets a model's package prove what classical code means there —
for instance, that in the classical model a register holding `X` holds exactly a value of `X`.

When a specification holds a type the model cannot hold, elaboration fails on `CanHold C X`, and the
model's documentation says what it can hold.
-/
import ACLang.Target.Sample

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

/-- **The classical data of a model**: which Lean types it can hold, the register for each, and the
uniform draw for each finite one. -/
class Classical (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
    where
  /-- The types the model can hold in a register. -/
  Can : Type → Prop
  /-- The register for a type it can hold. -/
  register : ∀ X, Can X → Register C X
  /-- The uniform draw, for a finite type it can hold. -/
  uniform : ∀ (X : Type) [Fintype X] [Nonempty X] (h : Can X),
    letI := register X h; Uniform C X
  /-- Every model holds a bare answer and a bit, and options and pairs of what it holds. -/
  canUnit : Can Unit
  canBool : Can Bool
  canOption : ∀ X, Can X → Can (Option X)
  canProd : ∀ X Y, Can X → Can Y → Can (X × Y)
  /-- Equivalent types can be held alike (e.g. a generated state `structure` equivalent to a product). -/
  canEquiv : ∀ {X Y : Type}, (X ≃ Y) → Can X → Can Y

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- `X` can be held in a register of the model. -/
class CanHold (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
    [Classical C] (X : Type) : Prop where
  /-- The model says so. -/
  can : Classical.Can C X

instance : CanHold C Unit := ⟨Classical.canUnit⟩
instance : CanHold C Bool := ⟨Classical.canBool⟩
instance (X : Type) [h : CanHold C X] : CanHold C (Option X) := ⟨Classical.canOption X h.can⟩
instance (X Y : Type) [h : CanHold C X] [h' : CanHold C Y] : CanHold C (X × Y) :=
  ⟨Classical.canProd X Y h.can h'.can⟩

/-- Any type equivalent to one the model can hold can itself be held. -/
theorem CanHold.ofEquiv {X Y : Type} (e : X ≃ Y) [h : CanHold C X] : CanHold C Y :=
  ⟨Classical.canEquiv e h.can⟩

/-- The register for a type the model can hold: the model's own. -/
instance (priority := low) CanHold.register (X : Type) [h : CanHold C X] : Register C X :=
  Classical.register X h.can

/-- The uniform draw for a finite type the model can hold: the model's own. -/
instance (priority := low) CanHold.uniform (X : Type) [Fintype X] [Nonempty X] [h : CanHold C X] :
    Uniform C X :=
  Classical.uniform X h.can

end ACLang
