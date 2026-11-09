/-
# Faces that carry quantum data

A question or an answer may carry data that cannot be copied: an object of the model, `Qubits n`,
beside classical values, `Bool × Qubits n`. Its classical components travel as one value in a
register, its quantum ones side by side after it. A **hybrid interface** `QIface C` says, at each
port, the classical parts' types and the quantum parts' objects; its `iface` is the interface of the
core it stands for, the question at port `j` being `reg (Q j) ⊗ ctx (QIn j)`.

A specification's face is hybrid when one of its questions carries quantum data, and a declaration
whose faces are hybrid, or that holds quantum data, is compiled with the context combinators
(`ACLang.Target.Context`), not as classical code.
-/
import ACLang.Target.Registers
import ACLang.Target.Code

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- A **hybrid interface**: at each port, the classical parts of the question and the answer, and
their quantum parts. -/
structure QIface where
  /-- The ports. -/
  Port : Type
  /-- The question's classical part. -/
  Q : Port → Type
  /-- The answer's classical part. -/
  A : Port → Type
  /-- The question's quantum parts. -/
  QIn : Port → List C
  /-- The answer's quantum parts. -/
  QOut : Port → List C
  /-- The model can hold the classical parts. -/
  [canQ : ∀ i, CanHold C (Q i)]
  [canA : ∀ i, CanHold C (A i)]

attribute [instance] QIface.canQ QIface.canA

variable {C}

/-- The interface of the core a hybrid interface stands for. -/
@[reducible] def QIface.iface (I : QIface C) : Interface C where
  Port := I.Port
  In i := ctx (reg C (I.Q i) :: I.QIn i)
  Out i := ctx (reg C (I.A i) :: I.QOut i)

/-- Two hybrid interfaces side by side. -/
@[reducible] def QIface.sum (I J : QIface C) : QIface C where
  Port := I.Port ⊕ J.Port
  Q | .inl i => I.Q i | .inr j => J.Q j
  A | .inl i => I.A i | .inr j => J.A j
  QIn | .inl i => I.QIn i | .inr j => J.QIn j
  QOut | .inl i => I.QOut i | .inr j => J.QOut j
  canQ | .inl i => I.canQ i | .inr j => J.canQ j
  canA | .inl i => I.canA i | .inr j => J.canA j

/-- The hybrid interface with no ports. -/
@[reducible] def QIface.empty : QIface C where
  Port := PEmpty
  Q := PEmpty.elim
  A := PEmpty.elim
  QIn := PEmpty.elim
  QOut := PEmpty.elim
  canQ i := i.elim
  canA i := i.elim

/-- The sum at the hybrid level *is* the sum in the core, port by port. -/
def QIface.sumRelabel (I J : QIface C) : Relabel (I.sum J).iface (I.iface ⊕ᵢ J.iface) where
  f := id
  hIn i := by cases i <;> rfl
  hOut i := by cases i <;> rfl

/-- A resource on the hybrid sum, on the core's sum: the same steps, port by port (as
`CIface.unsum`). -/
@[reducible] def QIface.unsum {I J : QIface C} (R : Resource (I.sum J).iface) :
    Resource (I.iface ⊕ᵢ J.iface) where
  State := R.State
  init := R.init
  step
    | .inl i => R.step (.inl i)
    | .inr j => R.step (.inr j)

end ACLang
