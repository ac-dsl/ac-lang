/-
# Quantum data in bodies

Declarations that hold data the model cannot copy: here an object `Q` of the test model that is not
a register, with a preparation, a channel and a measurement. Their faces are hybrid and their bodies
programs of the core.
-/
import ACLang
import ACLangTest.Model.KlPMF

open AcSpec ACLang ACLangTest.KlPMF CategoryTheory MonoidalCategory

noncomputable section

namespace ACLangTest.Quantum

model ACLangTest.KlPMF

/-- Quantum data, for the test: an object that is not a register. -/
def Q : KlPMF := KlPMF.of Bool
def prep : 𝟙_ KlPMF ⟶ Q := det fun _ => true
def prepPair : 𝟙_ KlPMF ⟶ Q ⊗ Q := det fun _ => (true, false)
def flipQ : Q ⟶ Q := det (!·)
def meas : Q ⟶ AC.reg KlPMF Bool := det id
/-- An operation with a classical argument. -/
def flipIf (b : Bool) : Q ⟶ Q := if b then flipQ else 𝟙 Q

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

/-- Eve's peek measures what is held, and prepares it afresh; the count is untouched. -/
example (k : ℕ) (b : Bool) :
    kernel (QBOX.res.step (.inr .Peek)) ((), (⟨k⟩, b)) = PMF.pure (b, (⟨k⟩, true)) := by
  simp only [HSystem.stepM, QBOX.hsys, QBOX.handle_E_Peek_eq, QBOX.O, QBOX.E, QBOX.QState,
    QIface.qInObj, qObj, HProg.eval, packQIso, writeQ, writeP, meas, prep,
    register_case, kernel_caseK, kernel_comp, kernel_whiskerLeft, kernel_whiskerRight,
    kernel_associator_hom, kernel_leftUnitor_hom, kernel_leftUnitor_inv, kernel_rightUnitor_inv,
    Iso.symm_hom, Iso.symm_inv, PMF.pure_bind, PMF.bind_bind]
  change (PMF.pure _).bind (fun p => (PMF.pure _).bind (fun a => (PMF.pure _).bind _)) = _
  simp [PMF.pure_bind]
  exact PMF.pure_bind _ _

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

-- A hybrid resource declared from another is on its faces: the two are compared on one interface.
resource QCHAN' := QCHAN with
  rule waiting: on E.Waiting do reply E.Is false

assumption chan_blind : eps_q := QCHAN ~[eps_q] QCHAN'

example : AC.Err ((QCHAN.H).iface ⊕ᵢ (QCHAN.E).iface) := eps_q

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

/-- Each hybrid declaration states its state, so that a proof names it without unsealing. -/
example := QBOX.State_eq
example := send.bob.State_eq

/-- Each sealed body opens to its code by its equation. -/
example := QCHAN.handle_B_Recv_eq
example := QCHAN.init_eq
example := send.bob.handle_B_Recv_eq
example := send.bob.init_eq

/-- A converter between hybrid faces is data (`N.hsys`), its state with it, and the converter is
the data's. -/
example : ACLang.HSystem (C := KlPMF) QBOX.B QCHAN.B := send.bob.hsys
example : send.bob = send.bob.hsys.conv := rfl
example : send.bob.hsys.S = send.bob.State := rfl

-- A classical value of the body (here a state field) as the argument of an operation.
protocol sendIf where
  assumes box : QBOX
  builds  ch  : QCHAN

  converter alice at A :=
    state b : Bool := true
    on out.Send x =>
      y <- flipIf b x
      box.Put y
      reply out.Sent

  converter bob at B :=
    on out.Recv =>
      (_, z) <- box.Take
      reply out.Got z

-- Two calls in a row, the first with a classical result and the second without, in a body that holds
-- quantum data (once the empty context lists had no element type, this generated ill-typed code).
resource TWOCALLS where
  interface A
    Send Q => Sent
    Tap  => Seen Bool
    Drop => Done
  interface E : Peek => Saw Bool
  state q : Q := prep
  rule send: on A.Send x do
    drop q
    q := x
    reply A.Sent
  rule tap: on A.Tap do reply A.Seen true
  rule kill: on A.Drop do reply A.Done
  rule peek: on E.Peek do reply E.Saw true

protocol twoCalls where
  assumes r : TWOCALLS
  builds  s : TWOCALLS

  converter a at A :=
    on out.Send x =>
      r.Send x
      reply out.Sent
    on out.Tap =>
      b <- r.Tap
      r.Drop
      reply out.Seen b
    on out.Drop =>
      r.Drop
      reply out.Done

claim send_secure : [ box : QBOX ] -[ send, 0 ]-> ch : QCHAN
where
  simulator sim :=
    state seen : Nat := 0
    helper bump :=
      seen := seen + 1
    on out.box.Peek =>
      bump
      w <- ch.Waiting
      reply out.box.Saw w

example : Prop := send_secure.statement
example := send_secure.sim.bump_eq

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

-- Unpacking a pair-producing quantum operation `(a, b) <- prepPair` into two quantum fields.
resource QPAIR where
  interface A : GetA => Got Q
  interface B : GetB => Got Q
  interface E : Reset => Done
  state qa : Q := prep
  state qb : Q := prep
  rule getA: on A.GetA do
    f <- prep
    let x := qa
    qa := f
    reply A.Got x
  rule getB: on B.GetB do
    f <- prep
    let x := qb
    qb := f
    reply B.Got x
  rule reset: on E.Reset do
    drop qa
    drop qb
    (a, b) <- prepPair
    qa := a
    qb := b
    reply E.Done

end ACLangTest.Quantum

end
