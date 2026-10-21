/-
# Quantum data in bodies

Declarations that hold data the model cannot copy: here an object `Q` of the test model that is not
a register, with a preparation, a channel and a measurement. Their faces are hybrid and their bodies
programs of the core.
-/
import ACLang
import ACLangTest.Model.KlPMFEff

open AcSpec ACLang ACLangTest.KlPMF CategoryTheory MonoidalCategory

noncomputable section

namespace ACLangTest.Quantum

model ACLangTest.KlPMF

/-- Quantum data, for the test: an object that is not a register. -/
def Q : KlPMF := KlPMF.of Bool
def prep : 𝟙_ KlPMF ⟶ Q := det fun _ => true
def flipQ : Q ⟶ Q := det (!·)
def meas : Q ⟶ AC.reg KlPMF Bool := det id

-- #region qbox
resource QBOX where
  -- Holds a qubit: Alice swaps one in, Bob takes it, Eve measures what is held.
  interface A : Put Q => Done
  interface B : Take => Got (Bool × Q)
  interface E : Peek => Saw Bool
  state q : Q := prep
  state n : Nat := 0
  rule put: on A.Put x do
    drop q
    q := x
    n := n + 1
    reply A.Done
  rule take: on B.Take do
    y <- prep
    let z := q
    q := y
    reply B.Got (n = 0, z)
  rule peek: on E.Peek do
    b <- meas q
    r <- prep
    q := r
    reply E.Saw b
-- #endregion

unseal QBOX.res in
/-- Eve's peek measures what is held, and prepares it afresh; the count is untouched. -/
example (k : ℕ) (b : Bool) :
    kernel (QBOX.res.step (.inr .Peek)) (((), ()), (k, (b, ()))) = PMF.pure ((b, ()), (k, (true, ()))) := by
  simp [QBOX.res, ACLang.caseAt, ACLang.writeAll, ACLang.intro, ACLang.join, ACLang.split,
    ACLang.appendIso, ACLang.mapAt, AC.Prog.eval, AC.Prog.precomp, meas, prep, PMF.pure_bind]
  exact (PMF.pure_bind _ _).trans (PMF.pure_bind _ _)

/-- A system of the core, its faces hybrid. -/
example : AC.Converter AC.Interface.empty ((QBOX.H).iface ⊕ᵢ (QBOX.E).iface) := QBOX

resource QCHAN where
  -- Sends a qubit, flipped, to Bob; Eve sees whether one is waiting.
  interface A : Send Q => Sent
  interface B : Recv => Got Q
  interface E : Waiting => Is Bool
  state q : Q := prep
  state full : Bool := false
  rule send: on A.Send x do
    drop q
    y <- flipQ x
    q := y
    full := true
    reply A.Sent
  rule recv: on B.Recv do
    r <- prep
    let z := q
    q := r
    full := false
    reply B.Got z
  rule waiting: on E.Waiting do reply E.Is full

-- Nobody attacking: nobody peeks.
blocking quiet for E of QBOX := skip
blocking quietC for E of QCHAN := skip

protocol send where
  assumes box : QBOX
  builds  ch  : QCHAN

  converter alice at A :=
    on out.Send x =>
      y <- flipQ x
      box.Put y
      reply out.Sent

  converter bob at B :=
    state got : Nat := 0
    on out.Recv =>
      (_, z) <- box.Take
      got := got + 1
      reply out.Got z

/-- The protocol is a converter of the core, between hybrid faces. -/
example : AC.Converter (C := KlPMF) (QBOX.H).iface (QCHAN.H).iface := send

claim send_secure : [ box : QBOX ] -[ send, 0 ]-> ch : QCHAN
where
  simulator sim :=
    on out.box.Peek =>
      w <- ch.Waiting
      reply out.box.Saw w

example : Prop := send_secure.statement

/-- error: `A` holds quantum data, which a corrupted party cannot leak: its record would copy it -/
#guard_msgs (error) in
protocol sendC where
  assumes box : QBOX
  builds  ch  : QCHAN
  converter alice at A :=
    on out.Send x =>
      box.Put x
      reply out.Sent
    corrupted: passive
  converter bob at B :=
    on out.Recv =>
      (_, z) <- box.Take
      reply out.Got z

end ACLangTest.Quantum

end
