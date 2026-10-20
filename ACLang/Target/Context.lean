/-
# Contexts, and the program combinators generated code is made of

A handler of a specification compiles to an `AC.Prog`. This file is the vocabulary it compiles to.

**Classical values never enter the category.** A classical value is a Lean value. Whenever one
arrives in a register — an answer, a measurement outcome, the classical part of a state — the program
looks at it straight away (`caseAt`), and the rest of the program is a Lean function of it. Classical
computation is therefore ordinary Lean. A classical value leaves again only by being prepared
(`Register.point`).

**Only what cannot be copied lives in the category**: quantum values and quantum state. They sit in a
*context*, a list of objects whose tensor `ctx Γ` is the object the program is at. Every combinator
names the context around the position it works at, `Γ₁ ++ A :: Γ₂`, explicitly, so the elaborator
writes literal lists and types check by computing on them.

| combinator | does |
|---|---|
| `split`, `join`, `appendIso` | cut or join the context at a position: associators and unitors only |
| `toFront` | bring one element to the front: the one place symmetry is used |
| `mapAt`, `intro`, `dropAt`, `pairAt` | apply a map at a position; prepare an element; discard one; pair two |
| `caseAt` | look at a register in the context, continue with a Lean function of its value |
| `callAt` | ask the inside the question at the front of the context; the answer arrives at the front |
| `forEach` | a classical loop, threading a classical state |

Every combinator comes with the equations that run it (`run_caseAt`, `run_callAt`, `eval_caseAt`) and
that push it through an `if` (the `_ite` lemmas), so that proofs never unfold its definition.
-/
import AC.System.Converter

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ## Contexts -/

/-- The object a context stands for: its elements, side by side, closed off by the unit. -/
@[reducible] def ctx : List C → C
  | [] => 𝟙_ C
  | A :: Γ => A ⊗ ctx Γ

@[simp] theorem ctx_nil : ctx ([] : List C) = 𝟙_ C := rfl
@[simp] theorem ctx_cons (A : C) (Γ : List C) : ctx (A :: Γ) = A ⊗ ctx Γ := rfl

/-- A context cut in two. -/
def appendIso : (Γ₁ Γ₂ : List C) → ctx (Γ₁ ++ Γ₂) ≅ ctx Γ₁ ⊗ ctx Γ₂
  | [], Γ₂ => (λ_ (ctx Γ₂)).symm
  | A :: Γ₁, Γ₂ => whiskerLeftIso A (appendIso Γ₁ Γ₂) ≪≫ (α_ A (ctx Γ₁) (ctx Γ₂)).symm

/-- A context cut at the element `A`: what is left of it, and `A` with what is right of it — the
shape `Register.case` looks at a register in. -/
def split (Γ₁ : List C) (A : C) (Γ₂ : List C) : ctx (Γ₁ ++ A :: Γ₂) ≅ ctx Γ₁ ⊗ (A ⊗ ctx Γ₂) :=
  appendIso Γ₁ (A :: Γ₂)

/-- Two contexts, joined. -/
def join (Γ₁ Γ₂ : List C) : ctx Γ₁ ⊗ ctx Γ₂ ≅ ctx (Γ₁ ++ Γ₂) :=
  (appendIso Γ₁ Γ₂).symm

/-- Apply `f` to the element at a position, leaving the rest alone. -/
def mapAt (Γ₁ Γ₂ : List C) {A B : C} (f : A ⟶ B) : ctx (Γ₁ ++ A :: Γ₂) ⟶ ctx (Γ₁ ++ B :: Γ₂) :=
  (split Γ₁ A Γ₂).hom ≫ (ctx Γ₁ ◁ (f ▷ ctx Γ₂)) ≫ (split Γ₁ B Γ₂).inv

/-- Prepare a new element at a position. -/
def intro (Γ₁ Γ₂ : List C) {A : C} (p : 𝟙_ C ⟶ A) : ctx (Γ₁ ++ Γ₂) ⟶ ctx (Γ₁ ++ A :: Γ₂) :=
  (join Γ₁ Γ₂).inv ≫ (ctx Γ₁ ◁ ((λ_ (ctx Γ₂)).inv ≫ (p ▷ ctx Γ₂))) ≫ (split Γ₁ A Γ₂).inv

/-- Discard the element at a position: quantumly a partial trace, written only where a
specification says `drop`. -/
def dropAt [Affine C] (Γ₁ Γ₂ : List C) (A : C) : ctx (Γ₁ ++ A :: Γ₂) ⟶ ctx (Γ₁ ++ Γ₂) :=
  (split Γ₁ A Γ₂).hom ≫ (ctx Γ₁ ◁ ((Affine.discard A ▷ ctx Γ₂) ≫ (λ_ (ctx Γ₂)).hom)) ≫
    (join Γ₁ Γ₂).hom

/-- Two adjacent elements, paired into one. -/
def pairAt (Γ₁ Γ₂ : List C) (A B : C) : ctx (Γ₁ ++ A :: B :: Γ₂) ≅ ctx (Γ₁ ++ (A ⊗ B) :: Γ₂) :=
  split Γ₁ A (B :: Γ₂) ≪≫ whiskerLeftIso (ctx Γ₁) (α_ A B (ctx Γ₂)).symm ≪≫
    (split Γ₁ (A ⊗ B) Γ₂).symm

/-- Bring the element at a position to the front. -/
def toFront [SymmetricCategory C] (Γ₁ : List C) (A : C) (Γ₂ : List C) :
    ctx (Γ₁ ++ A :: Γ₂) ≅ ctx (A :: (Γ₁ ++ Γ₂)) :=
  split Γ₁ A Γ₂ ≪≫ (α_ (ctx Γ₁) A (ctx Γ₂)).symm ≪≫ whiskerRightIso (β_ (ctx Γ₁) A) (ctx Γ₂) ≪≫
    α_ A (ctx Γ₁) (ctx Γ₂) ≪≫ whiskerLeftIso A (join Γ₁ Γ₂)

/-- The codomain of a morphism: how a context names what an operation produced, without the
elaborator having to know it. -/
@[reducible] def cod {A B : C} (_ : A ⟶ B) : C := B

/-! ## Programs -/

variable {P : Interface C}

/-- A classical loop: run `body` on each element of `xs` in turn, threading the classical state `s`,
then continue with `done`. The context is the same before and after each round. -/
def forEach {X S : Type} {A B : C} (xs : List X) (s : S)
    (body : X → S → (S → Prog P A B) → Prog P A B) (done : S → Prog P A B) : Prog P A B :=
  match xs with
  | [] => done s
  | x :: xs => body x s fun s' => forEach xs s' body done

/-- Look at the register for `X` at a position, and continue with a Lean function of its value. -/
def caseAt (X : Type) [Register C X] (Γ₁ Γ₂ : List C) {B : C}
    (k : X → Prog P (ctx (Γ₁ ++ Γ₂)) B) : Prog P (ctx (Γ₁ ++ reg C X :: Γ₂)) B :=
  .case X (ctx Γ₁) (ctx Γ₂) (split Γ₁ (reg C X) Γ₂).hom fun x => (k x).precomp (join Γ₁ Γ₂).hom

/-- Ask the question at the front of the context, at port `i`. The answer arrives at the front. -/
def callAt [SymmetricCategory C] (i : P.Port) (Γ : List C) {B : C}
    (k : Prog P (ctx (P.Out i :: Γ)) B) : Prog P (ctx (P.In i :: Γ)) B :=
  .call i (ctx Γ) (β_ (P.In i) (ctx Γ)).hom (k.precomp (β_ (ctx Γ) (P.Out i)).hom)

/-! ## Evaluating and running the combinators -/

/-- Looking at a register, evaluated. Holds by definition, but is deliberately not proved by `rfl`:
`simp` would then use it as a definitional rewrite, and the kernel would recheck each use by
unfolding — the model's `Register.case` first, which at the quantum model computes on matrices over
the whole state space. As a propositional rewrite, it is checked once. -/
@[simp] theorem eval_case (X : Type) [Register C X] (L R : C) {A B : C}
    (f : A ⟶ L ⊗ (reg C X ⊗ R)) (k : X → Prog (Interface.empty (C := C)) (L ⊗ R) B) :
    (Prog.case X L R f k).eval = Register.case f fun x => (k x).eval := id rfl

@[simp] theorem eval_caseAt (X : Type) [Register C X] (Γ₁ Γ₂ : List C) {B : C}
    (k : X → Prog (Interface.empty (C := C)) (ctx (Γ₁ ++ Γ₂)) B) :
    (caseAt X Γ₁ Γ₂ k).eval =
      Register.case (split Γ₁ (reg C X) Γ₂).hom fun x => (join Γ₁ Γ₂).hom ≫ (k x).eval := by
  simp [caseAt, eval_precomp]

/-- A program over an interface with no ports asks nothing: the morphism it is. (`AC.Prog.eval` is
this for `Interface.empty`; a classical interface with no ports is not that one by definition.) -/
def _root_.AC.Prog.close {P : Interface C} [IsEmpty P.Port] {A B : C} : Prog P A B → (A ⟶ B)
  | .ret f => f
  | .call i _ _ _ => isEmptyElim i
  | @Prog.case _ _ _ _ _ _ X inst _ _ f k =>
      @Register.case C _ _ X inst _ _ _ _ f fun x => (k x).close

@[simp] theorem _root_.AC.Prog.close_ret {P : Interface C} [IsEmpty P.Port] {A B : C} (f : A ⟶ B) :
    (Prog.ret f : Prog P A B).close = f := rfl

/-- Not proved by `rfl`, for the reason given at `eval_case`. -/
@[simp] theorem _root_.AC.Prog.close_case {P : Interface C} [IsEmpty P.Port] (X : Type) [Register C X]
    (L R : C) {A B : C} (f : A ⟶ L ⊗ (reg C X ⊗ R)) (k : X → Prog P (L ⊗ R) B) :
    (Prog.case X L R f k).close = Register.case f fun x => (k x).close := id rfl

@[simp] theorem close_precomp {P : Interface C} [IsEmpty P.Port] {A' A B : C} (m : A' ⟶ A)
    (p : Prog P A B) : (p.precomp m).close = m ≫ p.close := by
  cases p with
  | ret f => rfl
  | call i _ _ _ => exact (IsEmpty.false i).elim
  | case X L R f k => simp [Prog.precomp, Register.comp_case]

/-- β, at a position: a register just prepared holding `x`, looked at, selects the `x` branch. -/
theorem intro_eval_caseAt {X : Type} [Register C X] (Γ₁ Γ₂ : List C) {B : C} (x : X)
    (k : X → Prog (Interface.empty (C := C)) (ctx (Γ₁ ++ Γ₂)) B) :
    intro Γ₁ Γ₂ (Register.point x) ≫ (caseAt X Γ₁ Γ₂ k).eval = (k x).eval := by
  rw [eval_caseAt, Register.comp_case]
  have h : intro Γ₁ Γ₂ (Register.point x) ≫ (split Γ₁ (reg C X) Γ₂).hom =
      (join Γ₁ Γ₂).inv ≫ (ctx Γ₁ ◁ ((λ_ (ctx Γ₂)).inv ≫ (Register.point x ▷ ctx Γ₂))) := by
    simp [intro]
  rw [h, ← Register.comp_case, Register.case_point, Iso.inv_hom_id_assoc]

section run

variable (R : Resource P)

@[simp] theorem run_caseAt (X : Type) [Register C X] (Γ₁ Γ₂ : List C) {B : C}
    (k : X → Prog P (ctx (Γ₁ ++ Γ₂)) B) :
    run R (caseAt X Γ₁ Γ₂ k) =
      Register.case (((split Γ₁ (reg C X) Γ₂).hom ▷ R.State) ≫
          (α_ (ctx Γ₁) (reg C X ⊗ ctx Γ₂) R.State).hom ≫
          (ctx Γ₁ ◁ (α_ (reg C X) (ctx Γ₂) R.State).hom))
        fun x => (α_ (ctx Γ₁) (ctx Γ₂) R.State).inv ≫ ((join Γ₁ Γ₂).hom ▷ R.State) ≫
          run R (k x) := by
  simp [caseAt, run, run_precomp]

@[simp] theorem run_callAt [SymmetricCategory C] (i : P.Port) (Γ : List C) {B : C}
    (k : Prog P (ctx (P.Out i :: Γ)) B) :
    run R (callAt i Γ k) =
      ((β_ (P.In i) (ctx Γ)).hom ▷ R.State) ≫ (α_ (ctx Γ) (P.In i) R.State).hom ≫
        (ctx Γ ◁ R.step i) ≫ (α_ (ctx Γ) (P.Out i) R.State).inv ≫
        ((β_ (ctx Γ) (P.Out i)).hom ▷ R.State) ≫ run R k := by
  simp [callAt, run, run_precomp]

end run

/-! ## Case distinctions

A `when` compiles to Lean's `if` between programs. Unfolding a combinator would turn the `if` into a
`match` on it; these push the combinators through the `if` instead, so that a branch is taken as soon
as its condition is known. -/

section ite

variable (c : Prop) [Decidable c]

theorem precomp_ite {A' A B : C} (m : A' ⟶ A) (p q : Prog P A B) :
    (if c then p else q).precomp m = if c then p.precomp m else q.precomp m := by
  split_ifs <;> rfl

theorem comp_ite {A B D : C} (p q : Prog P A B) (r : Prog P B D) :
    (if c then p else q).comp r = if c then p.comp r else q.comp r := by
  split_ifs <;> rfl

theorem subst_ite {Q : Interface C} {T : C} (σ : ∀ j, Prog P (Q.In j ⊗ T) (Q.Out j ⊗ T)) {A B : C}
    (p q : Prog Q A B) : subst σ (if c then p else q) = if c then subst σ p else subst σ q := by
  split_ifs <;> rfl

theorem eval_ite {A B : C} (p q : Prog (Interface.empty (C := C)) A B) :
    (if c then p else q).eval = if c then p.eval else q.eval := by
  split_ifs <;> rfl

theorem run_ite (R : Resource P) {A B : C} (p q : Prog P A B) :
    run R (if c then p else q) = if c then run R p else run R q := by
  split_ifs <;> rfl

end ite

end ACLang
