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
names the context around the position it works at, `Γ₁ ++ᶜ A :: Γ₂`, explicitly, so the elaborator
writes literal lists and types check by computing on them.

| combinator | does |
|---|---|
| `split`, `join`, `appendIso` | cut or join the context at a position: associators and unitors only |
| `toFront` | bring one element to the front: the one place symmetry is used |
| `mapAt`, `intro`, `dropAt`, `pairAt` | apply a map at a position; prepare an element; discard one; pair two |
| `caseAt` | look at a register in the context, continue with a Lean function of its value |
| `callAt` | ask the inside the question at the front of the context; the answer arrives at the front |
| `forEach` | a classical loop, threading a classical state |

Every combinator comes with the equations that run it (`run_caseAt`, `run_callAt`, `eval_caseAt`,
in `ACLang.Target.Context.Basic`), so that proofs never unfold its definition.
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

theorem ctx_nil : ctx ([] : List C) = 𝟙_ C := rfl
theorem ctx_cons (A : C) (Γ : List C) : ctx (A :: Γ) = A ⊗ ctx Γ := rfl

/-- **Contexts side by side**: `List.append`, but reducible. A context computed from lists the generated
code writes out (`[] ++ᶜ Γ`, `[A] ++ᶜ Γ`, `regs [] ++ᶜ Γ`) is then that list by reduction, which `rw` and
`simp` see; with `List.append` they do not (it is not reducible), and every lemma about a generated
shape would need `erw`. -/
@[reducible] def capp : List C → List C → List C
  | [], Γ => Γ
  | A :: Γ₁, Γ₂ => A :: capp Γ₁ Γ₂

@[inherit_doc] infixl:65 " ++ᶜ " => capp

omit [Category.{v} C] [MonoidalCategory C] in
theorem capp_assoc (Γ₁ Γ₂ Γ₃ : List C) : (Γ₁ ++ᶜ Γ₂) ++ᶜ Γ₃ = Γ₁ ++ᶜ (Γ₂ ++ᶜ Γ₃) := by
  induction Γ₁ with
  | nil => rfl
  | cons A Γ₁ ih => exact congrArg (A :: ·) ih

omit [Category.{v} C] [MonoidalCategory C] in
@[simp] theorem capp_nil_right (Γ : List C) : Γ ++ᶜ [] = Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg (A :: ·) ih

/-- A context cut in two. -/
def appendIso : (Γ₁ Γ₂ : List C) → ctx (Γ₁ ++ᶜ Γ₂) ≅ ctx Γ₁ ⊗ ctx Γ₂
  | [], Γ₂ => (λ_ (ctx Γ₂)).symm
  | A :: Γ₁, Γ₂ => whiskerLeftIso A (appendIso Γ₁ Γ₂) ≪≫ (α_ A (ctx Γ₁) (ctx Γ₂)).symm

/-- A context cut at the element `A`: what is left of it, and `A` with what is right of it — the
shape `Register.case` looks at a register in. -/
def split (Γ₁ : List C) (A : C) (Γ₂ : List C) : ctx (Γ₁ ++ᶜ A :: Γ₂) ≅ ctx Γ₁ ⊗ (A ⊗ ctx Γ₂) :=
  appendIso Γ₁ (A :: Γ₂)

/-- Two contexts, joined. -/
def join (Γ₁ Γ₂ : List C) : ctx Γ₁ ⊗ ctx Γ₂ ≅ ctx (Γ₁ ++ᶜ Γ₂) :=
  (appendIso Γ₁ Γ₂).symm

/-- Apply `f` to the element at a position, leaving the rest alone. -/
def mapAt (Γ₁ Γ₂ : List C) {A B : C} (f : A ⟶ B) : ctx (Γ₁ ++ᶜ A :: Γ₂) ⟶ ctx (Γ₁ ++ᶜ B :: Γ₂) :=
  (split Γ₁ A Γ₂).hom ≫ (ctx Γ₁ ◁ (f ▷ ctx Γ₂)) ≫ (split Γ₁ B Γ₂).inv

/-- Prepare a new element at a position. -/
def intro (Γ₁ Γ₂ : List C) {A : C} (p : 𝟙_ C ⟶ A) : ctx (Γ₁ ++ᶜ Γ₂) ⟶ ctx (Γ₁ ++ᶜ A :: Γ₂) :=
  (join Γ₁ Γ₂).inv ≫ (ctx Γ₁ ◁ ((λ_ (ctx Γ₂)).inv ≫ (p ▷ ctx Γ₂))) ≫ (split Γ₁ A Γ₂).inv

/-- Discard the element at a position: quantumly a partial trace, written only where a
specification says `drop`. -/
def dropAt [Affine C] (Γ₁ Γ₂ : List C) (A : C) : ctx (Γ₁ ++ᶜ A :: Γ₂) ⟶ ctx (Γ₁ ++ᶜ Γ₂) :=
  (split Γ₁ A Γ₂).hom ≫ (ctx Γ₁ ◁ ((Affine.discard A ▷ ctx Γ₂) ≫ (λ_ (ctx Γ₂)).hom)) ≫
    (join Γ₁ Γ₂).hom

/-- Two adjacent elements, paired into one. -/
def pairAt (Γ₁ Γ₂ : List C) (A B : C) : ctx (Γ₁ ++ᶜ A :: B :: Γ₂) ≅ ctx (Γ₁ ++ᶜ (A ⊗ B) :: Γ₂) :=
  split Γ₁ A (B :: Γ₂) ≪≫ whiskerLeftIso (ctx Γ₁) (α_ A B (ctx Γ₂)).symm ≪≫
    (split Γ₁ (A ⊗ B) Γ₂).symm

/-- Bring the element at a position to the front. -/
def toFront [SymmetricCategory C] (Γ₁ : List C) (A : C) (Γ₂ : List C) :
    ctx (Γ₁ ++ᶜ A :: Γ₂) ≅ ctx (A :: (Γ₁ ++ᶜ Γ₂)) :=
  split Γ₁ A Γ₂ ≪≫ (α_ (ctx Γ₁) A (ctx Γ₂)).symm ≪≫ whiskerRightIso (β_ (ctx Γ₁) A) (ctx Γ₂) ≪≫
    α_ A (ctx Γ₁) (ctx Γ₂) ≪≫ whiskerLeftIso A (join Γ₁ Γ₂)

/-- Two contexts side by side, the first itself two: one context. -/
def assocJoin (Γ₁ Γ₂ Γ₃ : List C) : ctx (Γ₁ ++ᶜ Γ₂) ⊗ ctx Γ₃ ≅ ctx (Γ₁ ++ᶜ (Γ₂ ++ᶜ Γ₃)) :=
  whiskerRightIso (appendIso Γ₁ Γ₂) (ctx Γ₃) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (ctx Γ₁) (join Γ₂ Γ₃) ≪≫
    join Γ₁ (Γ₂ ++ᶜ Γ₃)

/-- The codomain of a morphism: how a context names what an operation produced, without the
elaborator having to know it. -/
@[reducible] def cod {A B : C} (_ : A ⟶ B) : C := B

/-- The left factor of a tensor codomain: used when unpacking `(a, b) <- op …`. -/
@[reducible] def codL {A B₁ B₂ : C} (_ : A ⟶ B₁ ⊗ B₂) : C := B₁

/-- The right factor of a tensor codomain: used when unpacking `(a, b) <- op …`. -/
@[reducible] def codR {A B₁ B₂ : C} (_ : A ⟶ B₁ ⊗ B₂) : C := B₂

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
    (k : X → Prog P (ctx (Γ₁ ++ᶜ Γ₂)) B) : Prog P (ctx (Γ₁ ++ᶜ reg C X :: Γ₂)) B :=
  .case X (ctx Γ₁) (ctx Γ₂) (split Γ₁ (reg C X) Γ₂).hom fun x => (k x).precomp (join Γ₁ Γ₂).hom

/-- Ask the question at the front of the context, at port `i`. The answer arrives at the front. -/
def callAt [SymmetricCategory C] (i : P.Port) (Γ : List C) {B : C}
    (k : Prog P (ctx (P.Out i :: Γ)) B) : Prog P (ctx (P.In i :: Γ)) B :=
  .call i (ctx Γ) (β_ (P.In i) (ctx Γ)).hom (k.precomp (β_ (ctx Γ) (P.Out i)).hom)

/-! ## Closing a program that asks nothing -/
/-- A program over an interface with no ports asks nothing: the morphism it is. (`AC.Prog.eval` is
this for `Interface.empty`; a classical interface with no ports is not that one by definition.) -/
def _root_.AC.Prog.close {P : Interface C} [IsEmpty P.Port] {A B : C} : Prog P A B → (A ⟶ B)
  | .ret f => f
  | .call i _ _ _ => isEmptyElim i
  | @Prog.case _ _ _ _ _ _ X inst _ _ f k =>
      @Register.case C _ _ X inst _ _ _ _ f fun x => (k x).close

@[simp] theorem _root_.AC.Prog.close_ret {P : Interface C} [IsEmpty P.Port] {A B : C} (f : A ⟶ B) :
    (Prog.ret f : Prog P A B).close = f := rfl

end ACLang
