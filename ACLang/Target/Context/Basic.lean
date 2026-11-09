/-
# Running the program combinators

The equations that evaluate and run the combinators of `ACLang.Target.Context.Defs`. Looking at a
register is stated with `Register.case`, so that proofs reason about it with the register's laws.
-/
import ACLang.Target.Context.Defs


universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable {P : Interface C}

/-- Looking at a register, evaluated. Holds by definition, but is deliberately not proved by `rfl`:
`simp` would then use it as a definitional rewrite, and the kernel would recheck each use by
unfolding — the model's `Register.case` first, which at the quantum model computes on matrices over
the whole state space. As a propositional rewrite, it is checked once. -/
@[simp] theorem eval_case (X : Type) [Register C X] (L R : C) {A B : C}
    (f : A ⟶ L ⊗ (reg C X ⊗ R)) (k : X → Prog (Interface.empty (C := C)) (L ⊗ R) B) :
    (Prog.case X L R f k).eval = Register.case f fun x => (k x).eval := id rfl

@[simp] theorem eval_caseAt (X : Type) [Register C X] (Γ₁ Γ₂ : List C) {B : C}
    (k : X → Prog (Interface.empty (C := C)) (ctx (Γ₁ ++ᶜ Γ₂)) B) :
    (caseAt X Γ₁ Γ₂ k).eval =
      Register.case (split Γ₁ (reg C X) Γ₂).hom fun x => (join Γ₁ Γ₂).hom ≫ (k x).eval := by
  simp [caseAt, eval_precomp]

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

section run

variable (R : Resource P)

@[simp] theorem run_caseAt (X : Type) [Register C X] (Γ₁ Γ₂ : List C) {B : C}
    (k : X → Prog P (ctx (Γ₁ ++ᶜ Γ₂)) B) :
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

end ACLang
