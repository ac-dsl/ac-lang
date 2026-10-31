/-
# Classical code, as Lean data

Most of a specification is classical: a handler reads its state, draws, asks the systems it sits
on, computes, and answers. Such a handler is generated as a Lean function into `Eff`, the free monad
on two effects — **draw** uniformly, **ask** a question at a port — and compiled into the core once,
by `Eff.toProg`.

This is what keeps proofs cheap. Every fact about the compilation is proved once, by induction on
`Eff`, instead of in every proof by unfolding generated morphisms: what a classical handler is in a
given model (for the classical model, a `PMF` computation), how handlers compose, and its VCVio
reading. Classical reasoning about a specification therefore happens in Lean, on Lean functions.

* A **classical interface** `CIface C` has ports whose questions and answers are Lean types held in
  registers. Its `iface` is the interface of the core it stands for.
* A **classical handler** for a state of register types `Ts` answers each port by a Lean function of
  the question and the state's values.
* `Eff.toProg` compiles code; `CIface.Handler.answer` compiles a handler into the program a
  converter's or a resource's port is answered by. The state is `ctx (regs Ts)`, and the question
  sits in front of it, so no rearrangement is needed: the domain is `ctx (regs (Q :: Ts))`.
-/
import ACLang.Target.Registers

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- A **classical interface**: ports, and at each the Lean types of its question and answer, both
of which the model can hold. -/
structure CIface where
  /-- The ports. -/
  Port : Type
  /-- The question at a port. -/
  Q : Port → Type
  /-- The answer at a port. -/
  A : Port → Type
  /-- The model can hold the questions. -/
  [canQ : ∀ i, CanHold C (Q i)]
  /-- The model can hold the answers. -/
  [canA : ∀ i, CanHold C (A i)]

attribute [instance] CIface.canQ CIface.canA

variable {C}

/-- The interface of the core a classical interface stands for. -/
@[reducible] def CIface.iface (I : CIface C) : Interface C where
  Port := I.Port
  In i := reg C (I.Q i)
  Out i := reg C (I.A i)

/-- The classical interface with no ports. -/
@[reducible] def CIface.empty : CIface C where
  Port := PEmpty
  Q := PEmpty.elim
  A := PEmpty.elim
  canQ i := i.elim
  canA i := i.elim

/-- Two classical interfaces side by side, at the classical level: classical code asks at the ports
of one interface, so a converter sitting on several resources asks at their sum. -/
@[reducible] def CIface.sum (I J : CIface C) : CIface C where
  Port := I.Port ⊕ J.Port
  Q | .inl i => I.Q i | .inr j => J.Q j
  A | .inl i => I.A i | .inr j => J.A j
  canQ | .inl i => I.canQ i | .inr j => J.canQ j
  canA | .inl i => I.canA i | .inr j => J.canA j

/-- The sum at the classical level *is* the sum in the core, port by port: the relabelling a relay
between the two is built from. Reducible, as the relabellings of the core are, so that a relay's
ports reduce where a proof computes with it. -/
@[reducible] def CIface.sumRelabel (I J : CIface C) : Relabel (I.sum J).iface (I.iface ⊕ᵢ J.iface) where
  f := id
  hIn i := by cases i <;> rfl
  hOut i := by cases i <;> rfl

/-- The same, the other way. -/
@[reducible] def CIface.sumRelabel' (I J : CIface C) : Relabel (I.iface ⊕ᵢ J.iface) (I.sum J).iface where
  f := id
  hIn i := by cases i <;> rfl
  hOut i := by cases i <;> rfl

/-- **A resource on the classical sum, on the core's sum**: the same steps, port by port. On each
port the two sums agree by `rfl`, so no relay stands between them: a generated resource is this,
and its steps are its handler's. -/
@[reducible] def CIface.unsum {I J : CIface C} (R : Resource (I.sum J).iface) :
    Resource (I.iface ⊕ᵢ J.iface) where
  State := R.State
  init := R.init
  step
    | .inl i => R.step (.inl i)
    | .inr j => R.step (.inr j)

/-- **Classical code** asking questions of `I`: the free monad on uniform draws and questions. -/
inductive Eff (I : CIface C) (α : Type) : Type 1
  /-- Finish with `a`. -/
  | pure (a : α) : Eff I α
  /-- Draw `x` uniformly from `X`, and continue with `k x`. -/
  | draw (X : Type) [Fintype X] [Nonempty X] [CanHold C X] (k : X → Eff I α) :
      Eff I α
  /-- Ask `q` at port `i`, and continue with `k` of the answer. -/
  | ask (i : I.Port) (q : I.Q i) (k : I.A i → Eff I α) : Eff I α

namespace Eff

variable {I : CIface C} {α β γ : Type}

/-- Run `c`, then `f` of its result. -/
def bind : Eff I α → (α → Eff I β) → Eff I β
  | pure a, f => f a
  | draw X k, f => draw X fun x => bind (k x) f
  | ask i q k, f => ask i q fun a => bind (k a) f

instance : Monad (Eff I) where
  pure := pure
  bind := bind

/-- The constructor is the monad's `pure`: the normal form `simp` works with. -/
@[simp] theorem pure_eq (b : α) : (Eff.pure b : Eff I α) = Pure.pure b := rfl

@[simp] theorem pure_bind' (a : α) (f : α → Eff I β) : (Pure.pure a : Eff I α) >>= f = f a := rfl

@[simp] theorem draw_bind (X : Type) [Fintype X] [Nonempty X] [CanHold C X]
    (k : X → Eff I α) (f : α → Eff I β) : draw X k >>= f = draw X fun x => k x >>= f := rfl

@[simp] theorem ask_bind (i : I.Port) (q : I.Q i) (k : I.A i → Eff I α) (f : α → Eff I β) :
    ask i q k >>= f = ask i q fun a => k a >>= f := rfl

theorem bind_pure' (c : Eff I α) : c >>= (fun a => (pure a : Eff I α)) = c := by
  induction c with
  | pure a => rfl
  | draw X k ih => exact congrArg (draw X) (funext ih)
  | ask i q k ih => exact congrArg (ask i q) (funext ih)

theorem bind_assoc' (c : Eff I α) (f : α → Eff I β) (g : β → Eff I γ) :
    c >>= f >>= g = c >>= fun a => f a >>= g := by
  induction c with
  | pure a => rfl
  | draw X k ih => exact congrArg (draw X) (funext ih)
  | ask i q k ih => exact congrArg (ask i q) (funext ih)

instance : LawfulMonad (Eff I) := LawfulMonad.mk'
  (id_map := fun c => bind_pure' c)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc')

/-- Draw uniformly from `X`. -/
def uniform (X : Type) [Fintype X] [Nonempty X] [CanHold C X] : Eff I X :=
  draw X pure

/-- Ask `q` at port `i`. -/
def query (i : I.Port) (q : I.Q i) : Eff I (I.A i) :=
  ask i q pure

/-- Code that asks nothing, as code over any interface: a randomised algorithm, run by a handler. -/
def lift : Eff (CIface.empty (C := C)) α → Eff I α
  | pure a => pure a
  | draw X k => draw X fun x => lift (k x)
  | ask i _ _ => i.elim

/-- Code asking `I`, as code asking `I` beside `J`. -/
def left {J : CIface C} : Eff I α → Eff (I.sum J) α
  | pure a => pure a
  | draw X k => draw X fun x => left (k x)
  | ask i q k => ask (.inl i) q fun a => left (k a)

/-! ## Compiling classical code -/

/-- **Compile** classical code at the context `Γ`, continuing with `k` of its result. A draw is
`sampleAt`; a question is prepared at the front, asked, and its answer looked at. -/
def toProg {Γ : List C} {B : C} : Eff I α → (α → Prog I.iface (ctx Γ) B) → Prog I.iface (ctx Γ) B
  | pure a, k => k a
  | draw X c, k => sampleAt X Γ fun x => toProg (c x) k
  | ask i q c, k =>
      (callAt (P := I.iface) i Γ (caseAt (I.A i) [] Γ fun a => toProg (c a) k)).precomp
        (intro [] Γ (Register.point q))

@[simp] theorem toProg_pure {Γ : List C} {B : C} (a : α) (k : α → Prog I.iface (ctx Γ) B) :
    toProg (Pure.pure a : Eff I α) k = k a := rfl

end Eff

/-! ## Handlers

`CIface.empty.iface.Port` is `PEmpty` at reducible transparency, so Mathlib's `IsEmpty PEmpty` is
found for it. An instance stated for `CIface.empty (C := C)` would be keyed at `IsEmpty PEmpty`
too, with `C` left for instance search to guess: it sent every `IsEmpty PEmpty` search into the
categories of Mathlib until it timed out. -/

/-- Look at the registers of `Ts`, which make up the whole context, and continue with a Lean
function of their values. -/
def readVals {P : Interface C} {B : C} :
    (Ts : List (RegTy C)) → (Vals Ts → Prog P (𝟙_ C) B) → Prog P (ctx (regs Ts)) B
  | [], k => k ⟨⟩
  | T :: Ts, k => .case T.X (𝟙_ C) (ctx (regs Ts)) (λ_ _).inv fun x =>
      (readVals Ts fun vs => k (x, vs)).precomp (λ_ _).hom

/-- Prepare the registers of `Ts` holding `v`. -/
def writeVals : (Ts : List (RegTy C)) → Vals Ts → (𝟙_ C ⟶ ctx (regs Ts))
  | [], _ => 𝟙 _
  | _ :: Ts, (x, vs) => (λ_ _).inv ≫ (Register.point x ⊗ₘ writeVals Ts vs)

/-- A **classical handler** for the ports of `O`, over the inside `I`, with classical state `Ts`:
for each port, a Lean function of the question and the state's values to code computing the answer
and the next values. -/
abbrev CIface.Handler (I O : CIface C) (Ts : List (RegTy C)) :=
  ∀ j, O.Q j → Vals Ts → Eff I (O.A j × Vals Ts)

/-- The program answering port `j`: read the question and the state, run the code, write the answer
and the next state. -/
def CIface.Handler.answer {I O : CIface C} {Ts : List (RegTy C)} (h : CIface.Handler I O Ts) (j : O.Port) :
    Prog I.iface (O.iface.In j ⊗ ctx (regs Ts)) (O.iface.Out j ⊗ ctx (regs Ts)) :=
  readVals (RegTy.of (O.Q j) :: Ts) fun (q, v) =>
    (h j q v).toProg (Γ := []) fun (a, v') => .ret (writeVals (RegTy.of (O.A j) :: Ts) (a, v'))

/-- **A classical converter**, from its handler and its initial code. -/
@[reducible] def CIface.Handler.conv {I O : CIface C} {Ts : List (RegTy C)} (init : Eff (CIface.empty (C := C)) (Vals Ts))
    (h : CIface.Handler I O Ts) : Converter I.iface O.iface where
  State := ctx (regs Ts)
  init := (init.toProg (Γ := []) fun v => .ret (writeVals Ts v)).close
  answer := h.answer

/-- **A classical resource**: a handler that asks nothing. Reducible, as `conv` is: its `State` must
reduce where a proof computes with it. -/
@[reducible] def CIface.Handler.res {O : CIface C} {Ts : List (RegTy C)} (init : Eff (CIface.empty (C := C)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) : Resource O.iface where
  State := ctx (regs Ts)
  init := (init.toProg (Γ := []) fun v => .ret (writeVals Ts v)).close
  step j := (h.answer j).close

end ACLang
