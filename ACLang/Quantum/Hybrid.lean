/-
# Faces that carry quantum data

A question or an answer may carry data that cannot be copied: an object of the model, `Qubits n`,
beside classical values, `Bool × Qubits n`. Its classical components travel as one value in a
register — none at all when there are none (`Unit`) — its quantum ones side by side after it. A
**hybrid interface** `QIface C` says, at each port, the registers of the classical parts and the
quantum parts' objects; its `iface` is the interface of the core it stands for, the question at port
`j` being `ctx (regs (Q j) ++ᶜ QIn j)`. Registers are read and written as the fields are
(`readAll`, `writeAll`), so a proof meets one kind of register.

A specification's face is hybrid when one of its questions carries quantum data, and a declaration
whose faces are hybrid, or that holds quantum data, is compiled with the context combinators
(`ACLang.Target.Context`), not as classical code.
-/
import ACLang.Target.Registers
import ACLang.Target.Code
import ACLang.Target.Footprint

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
  /-- The registers of the question's classical part: none when it is `Unit`. -/
  Q : Port → List (RegTy C)
  /-- The registers of the answer's classical part. -/
  A : Port → List (RegTy C)
  /-- The question's quantum parts. -/
  QIn : Port → List C
  /-- The answer's quantum parts. -/
  QOut : Port → List C

variable {C}

/-- The interface of the core a hybrid interface stands for. -/
@[reducible] def QIface.iface (I : QIface C) : Interface C where
  Port := I.Port
  In i := ctx (regs (I.Q i) ++ᶜ I.QIn i)
  Out i := ctx (regs (I.A i) ++ᶜ I.QOut i)

/-- Two hybrid interfaces side by side. -/
@[reducible] def QIface.sum (I J : QIface C) : QIface C where
  Port := I.Port ⊕ J.Port
  Q | .inl i => I.Q i | .inr j => J.Q j
  A | .inl i => I.A i | .inr j => J.A j
  QIn | .inl i => I.QIn i | .inr j => J.QIn j
  QOut | .inl i => I.QOut i | .inr j => J.QOut j

/-- The hybrid interface with no ports. -/
@[reducible] def QIface.empty : QIface C where
  Port := PEmpty
  Q := PEmpty.elim
  A := PEmpty.elim
  QIn := PEmpty.elim
  QOut := PEmpty.elim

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

/-- **A hybrid resource, as data**: the registers of its classical fields, its quantum fields, the
preparation of its state, and at each port its footprint and its handler. The footprint says how the handler uses
each classical field (`mc`: not at all, reading it, or owning it) and which quantum fields it holds (`mq`); the
handler gets the question's classical part and the values of the fields it reads and owns, holds the quantum fields
it holds, and gives back the new values of the fields it owns. The language emits one (`N.hres`) for each resource
holding quantum data, and the resource is `N.hres.res`: proofs state facts about the data, the core reads the
resource. -/
structure HRes (I : QIface C) where
  /-- The classical fields' registers. -/
  Ts : List (RegTy C)
  /-- The quantum fields. -/
  qf : List C
  /-- The state, prepared. -/
  init : 𝟙_ C ⟶ ctx (regs Ts ++ᶜ qf)
  /-- How the handler at each port uses each classical field. -/
  mc : I.Port → List Use
  /-- The quantum fields the handler at each port holds. -/
  mq : I.Port → List Bool
  /-- The handler at each port. -/
  handle : (j : I.Port) → Vals (I.Q j) → Vals (readT (mc j) Ts) → Vals (ownT (mc j) Ts) →
    QCode (Interface.empty (C := C)) (I.QIn j ++ᶜ pick (mq j) qf) (I.QOut j ++ᶜ pick (mq j) qf)
      (Vals (I.A j) × Vals (ownT (mc j) Ts))

/-- **The step at a port**, on its footprint (`actH`): the question read, the handler run, its answer and its
owned fields written; the other fields untouched. -/
@[reducible] def HRes.step {I : QIface C} (R : HRes I) (j : I.Port) :
    I.iface.In j ⊗ ctx (regs R.Ts ++ᶜ R.qf) ⟶ I.iface.Out j ⊗ ctx (regs R.Ts ++ᶜ R.qf) :=
  actH (R.mq j) R.qf (R.mc j) R.Ts fun r o =>
    (QCode.answerH (I.Q j) (I.QIn j) (pick (R.mq j) R.qf) [] fun q _ =>
      QCode.outF (I.QOut j) (pick (R.mq j) R.qf) (ownT (R.mc j) R.Ts) (I.A j) (R.handle j q r o)).eval

/-- The resource a hybrid resource's data stand for: its state the fields' registers then its quantum
fields; its steps act on their footprints. -/
@[reducible] def HRes.res {I : QIface C} (R : HRes I) : Resource I.iface where
  State := ctx (regs R.Ts ++ᶜ R.qf)
  init := R.init
  step := R.step

/-- A hybrid resource on two interfaces side by side, seen on the left one: the same state, its
handlers at the left ports. -/
@[reducible] def HRes.restrictL {I J : QIface C} (R : HRes (I.sum J)) : HRes I where
  Ts := R.Ts
  qf := R.qf
  init := R.init
  mc i := R.mc (.inl i)
  mq i := R.mq (.inl i)
  handle i := R.handle (.inl i)

/-- A hybrid resource on two interfaces side by side, seen on the right one. -/
@[reducible] def HRes.restrictR {I J : QIface C} (R : HRes (I.sum J)) : HRes J where
  Ts := R.Ts
  qf := R.qf
  init := R.init
  mc j := R.mc (.inr j)
  mq j := R.mq (.inr j)
  handle j := R.handle (.inr j)

/-- **A converter between hybrid faces, as data**: as `HRes`, its handlers code that asks the inner
face. The language emits one (`N.hconv`) for each converter from one hybrid face to another, every
port with a handler, and the converter is `N.hconv.conv`. -/
structure HConv (I J : QIface C) where
  /-- The classical fields' registers. -/
  Ts : List (RegTy C)
  /-- The quantum fields. -/
  qf : List C
  /-- The state, prepared. -/
  init : 𝟙_ C ⟶ ctx (regs Ts ++ᶜ qf)
  /-- The handler at each port of the outer face. -/
  handle : (j : J.Port) → Vals (J.Q j) → Vals Ts →
    QCode I.iface (J.QIn j ++ᶜ qf) (J.QOut j ++ᶜ qf) (Vals (J.A j) × Vals Ts)

/-- The converter a hybrid converter's data stand for, its answers as a resource's steps. -/
@[reducible] def HConv.conv {I J : QIface C} (Y : HConv I J) : Converter I.iface J.iface where
  State := ctx (regs Y.Ts ++ᶜ Y.qf)
  init := Y.init
  answer j := QCode.answerH (J.Q j) (J.QIn j) Y.qf Y.Ts fun q v =>
    QCode.outH (J.QOut j) Y.qf Y.Ts (J.A j) (Y.handle j q v)

end ACLang
