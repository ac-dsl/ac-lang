/-
# Compiled code, run

What compiling classical code (`Eff.toProg`) does, proved once: compilation is a monad morphism
(`Eff.toProg_bind`); what follows compiled code can be done at each of its ends; running it, a state
just written is read back (`writeVals_run_readVals`, the register β-law for a whole state).
-/
import ACLang.Target.Eff.Defs
import ACLang.Target.Context.Basic
import AC.System.Equiv
universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
section prog

variable {P : Interface C}

theorem precomp_precomp {A'' A' A B : C} (m' : A'' ⟶ A') (m : A' ⟶ A) (p : Prog P A B) :
    (p.precomp m).precomp m' = p.precomp (m' ≫ m) := by
  cases p <;> simp [Prog.precomp]

theorem precomp_comp {A' A B D : C} (m : A' ⟶ A) (p : Prog P A B) (q : Prog P B D) :
    (p.precomp m).comp q = (p.comp q).precomp m := by
  cases p with
  | ret f => exact (precomp_precomp m f q).symm
  | _ => rfl

theorem caseAt_comp (X : Type) [Register C X] (Γ₁ Γ₂ : List C) {B D : C}
    (k : X → Prog P (ctx (Γ₁ ++ᶜ Γ₂)) B) (q : Prog P B D) :
    (caseAt X Γ₁ Γ₂ k).comp q = caseAt X Γ₁ Γ₂ fun x => (k x).comp q := by
  simp [caseAt, Prog.comp, precomp_comp]

variable [SymmetricCategory C] [Model C]

omit [Model C] in
theorem callAt_comp (i : P.Port) (Γ : List C) {B D : C} (k : Prog P (ctx (P.Out i :: Γ)) B)
    (q : Prog P B D) : (callAt i Γ k).comp q = callAt i Γ (k.comp q) := by
  simp [callAt, Prog.comp, precomp_comp]

theorem sampleAt_comp (X : Type) [Fintype X] [Nonempty X] [Register C X] [Uniform C X]
    (Γ : List C) {B D : C} (k : X → Prog P (ctx Γ) B) (q : Prog P B D) :
    (sampleAt X Γ k).comp q = sampleAt X Γ fun x => (k x).comp q := by
  simp [sampleAt, precomp_comp, caseAt_comp]

variable [Classical C]

/-- Compilation is a monad morphism, in continuation-passing form: compiling `c >>= f` is compiling
`c`, continuing with the compilation of `f`. -/
theorem Eff.toProg_bind {I : CIface C} {α β : Type} {Γ : List C} {B : C} (c : Eff I α) (f : α → Eff I β)
    (k : β → Prog I.iface (ctx Γ) B) : Eff.toProg (c >>= f) k = Eff.toProg c fun a => Eff.toProg (f a) k := by
  induction c with
  | pure a => rfl
  | draw X c ih => simp only [Eff.draw_bind, Eff.toProg, ih]
  | ask i q c ih => simp only [Eff.ask_bind, Eff.toProg, ih]


/-- What follows compiled code can be done at each of its ends. -/
theorem Eff.toProg_comp {I : CIface C} {α : Type} {Γ : List C} {B D : C} (c : Eff I α)
    (k : α → Prog I.iface (ctx Γ) B) (q : Prog I.iface B D) :
    (c.toProg k).comp q = c.toProg fun a => (k a).comp q := by
  induction c with
  | pure a => rfl
  | draw X c ih => simp only [Eff.toProg, sampleAt_comp, ih]
  | ask i q' c ih => simp only [Eff.toProg, precomp_comp, callAt_comp, caseAt_comp, ih]

/-- Compiling `g <$> c` is compiling `c`, continuing with `g` of its result. -/
theorem Eff.toProg_map {I : CIface C} {α β : Type} {Γ : List C} {B : C} (g : α → β) (c : Eff I α)
    (k : β → Prog I.iface (ctx Γ) B) : (g <$> c).toProg k = c.toProg fun a => k (g a) :=
  Eff.toProg_bind c (fun a => pure (g a)) k

theorem readVals_comp {B D : C} :
    (Ts : List (RegTy C)) → (k : Vals Ts → Prog P (𝟙_ C) B) → (q : Prog P B D) →
      (readVals Ts k).comp q = readVals Ts fun v => (k v).comp q
  | [], _, _ => rfl
  | T :: Ts, k, q => by
    simp only [readVals, Prog.comp, precomp_comp, readVals_comp Ts]

end prog

/-! ## Running: what follows can be done at every end, and a state just written is read back -/

variable [SymmetricCategory C] [Model C] [Classical C]

section run

variable {I : CIface C} (R : Resource I.iface)

/-- What follows running compiled code can be done at each of its ends. -/
theorem run_toProg_comp {α : Type} {Γ : List C} {B D : C} (c : Eff I α)
    {k : α → Prog I.iface (ctx Γ) B} {k' : α → Prog I.iface (ctx Γ) D} {X : B ⊗ R.State ⟶ D ⊗ R.State}
    (h : ∀ a, run R (k a) ≫ X = run R (k' a)) :
    run R (c.toProg k) ≫ X = run R (c.toProg k') := by
  induction c with
  | pure a => exact h a
  | draw X c ih =>
    simp only [Eff.toProg, sampleAt, run_precomp, run_caseAt, Category.assoc, Register.case_comp, ih]
  | ask i q c ih =>
    simp only [Eff.toProg, run_precomp, run_callAt, run_caseAt, Category.assoc, Register.case_comp,
      ih]

/-- What follows reading every register can be done in every branch. -/
theorem run_readVals_comp {P : Interface C} (R : Resource P) {B D : C} :
    (Ts : List (RegTy C)) → {k : Vals Ts → Prog P (𝟙_ C) B} → {k' : Vals Ts → Prog P (𝟙_ C) D} →
      {X : B ⊗ R.State ⟶ D ⊗ R.State} → (∀ v, run R (k v) ≫ X = run R (k' v)) →
      run R (readVals Ts k) ≫ X = run R (readVals Ts k')
  | [], _, _, _, h => h ⟨⟩
  | T :: Ts, _, _, _, h => by
    simp only [readVals, run, run_precomp, Category.assoc, Register.case_comp]
    congr 1
    funext x
    rw [run_readVals_comp R Ts fun vs => h (x, vs)]

/-- **A state just written is read back**: the register β-law, for a whole state. -/
@[reassoc] theorem writeVals_run_readVals {P : Interface C} (R : Resource P) {B : C} :
    (Ts : List (RegTy C)) → (v : Vals Ts) → (k : Vals Ts → Prog P (𝟙_ C) B) →
      (writeVals Ts v ▷ R.State) ≫ run R (readVals Ts k) = run R (k v)
  | [], ⟨⟩, k => by simp [writeVals, readVals]
  | T :: Ts, (x, vs), k => by
    simp only [readVals, run, run_precomp, Register.comp_case]
    calc _ = Register.case ((writeVals Ts vs ▷ R.State) ≫ (λ_ _).inv ≫
          (𝟙_ C ◁ ((λ_ _).inv ≫ (Register.point x ▷ (ctx (regs Ts) ⊗ R.State)))))
          (fun y => (α_ (𝟙_ C) (ctx (regs Ts)) R.State).inv ≫ ((λ_ _).hom ▷ R.State) ≫
            run R (readVals Ts fun vs => k (y, vs))) := by
          congr 1
          simp only [writeVals, tensorHom_def']
          monoidal
      _ = _ := by
          rw [← Register.comp_case, ← Register.comp_case, Register.case_point,
            ← writeVals_run_readVals R Ts vs (fun vs => k (x, vs))]
          monoidal

/-- β, evaluated. -/
theorem writeVals_eval_readVals {B : C} (Ts : List (RegTy C)) (v : Vals Ts)
    (k : Vals Ts → Prog (Interface.empty (C := C)) (𝟙_ C) B) :
    writeVals Ts v ≫ (readVals Ts k).eval = (k v).eval := by
  simp only [eval_eq_run]
  rw [rightUnitor_inv_naturality_assoc, reassoc_of% (writeVals_run_readVals Resource.trivial Ts v k)]

/-- Reading every register and preparing what the values say, run: the same, evaluated, beside the
resource's state. -/
theorem run_readVals_ret {P : Interface C} (R : Resource P) {B : C} :
    (Ts : List (RegTy C)) → (g : Vals Ts → (𝟙_ C ⟶ B)) →
      run R (readVals Ts fun v => .ret (g v)) =
        (readVals (P := Interface.empty (C := C)) Ts fun v => .ret (g v)).eval ▷ R.State
  | [], g => by simp [readVals]
  | T :: Ts, g => by
    simp only [readVals, run, run_precomp, eval_case, eval_precomp, Register.case_whiskerRight,
      run_readVals_ret R Ts]
    congr 1
    funext x
    simp only [comp_whiskerRight]

omit [SymmetricCategory C] [Model C] [Classical C] in
theorem close_comp {P : Interface C} [IsEmpty P.Port] {A B D : C} :
    (p : Prog P A B) → (q : Prog P B D) → (p.comp q).close = p.close ≫ q.close
  | .ret f, q => by simp [Prog.comp]
  | .call i _ _ _, _ => (IsEmpty.false i).elim
  | @Prog.case _ _ _ _ _ _ X _ L R f k, q => by
    simp [Prog.comp, close_comp, Register.case_comp]

/-- Compiled code that asks nothing, with equal ends: the same morphism. -/
theorem close_toProg_congr {I : CIface C} [IsEmpty I.Port] {α : Type} {B : C}
    {k k' : α → Prog I.iface (ctx []) B} (h : ∀ a, (k a).close = (k' a).close) :
    (c : Eff I α) → (c.toProg k).close = (c.toProg k').close
  | .pure a => h a
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ c => by
    simp [Eff.toProg, sampleAt, caseAt, close_toProg_congr h (c _)]
  | .ask i _ _ => (IsEmpty.false i).elim

/-- What follows compiled code that asks nothing can be done at each of its ends. -/
theorem close_toProg_comp {I : CIface C} [IsEmpty I.Port] {α : Type} {B D : C} (c : Eff I α)
    (k : α → Prog I.iface (ctx []) B) (g : B ⟶ D) :
    (c.toProg k).close ≫ g = (c.toProg fun a => (k a).comp (.ret g)).close := by
  rw [← Eff.toProg_comp, close_comp, Prog.close_ret]

omit [SymmetricCategory C] [Model C] [Classical C] in
/-- Work on the right context can be done in every branch. -/
theorem Register.case_right {X : Type} [Register C X] {A L R R' D : C}
    (f : A ⟶ L ⊗ (reg C X ⊗ R)) (r : R ⟶ R') (g : X → (L ⊗ R' ⟶ D)) :
    Register.case (f ≫ (L ◁ (reg C X ◁ r))) g = Register.case f fun x => (L ◁ r) ≫ g x := by
  simpa [id_tensorHom] using Register.case_context f (𝟙 L) r g

omit [SymmetricCategory C] [Model C] [Classical C] in
/-- β, at a position, running: a register just prepared holding `x`, looked at, selects the `x`
branch. -/
theorem intro_run_caseAt {P : Interface C} (R : Resource P) {X : Type} [Register C X]
    (Γ₁ Γ₂ : List C) {B : C} (x : X) (k : X → Prog P (ctx (Γ₁ ++ᶜ Γ₂)) B) :
    (intro Γ₁ Γ₂ (Register.point x) ▷ R.State) ≫ run R (caseAt X Γ₁ Γ₂ k) = run R (k x) := by
  rw [run_caseAt, Register.comp_case]
  have e : (intro Γ₁ Γ₂ (Register.point x) ▷ R.State) ≫ ((split Γ₁ (reg C X) Γ₂).hom ▷ R.State) ≫
        (α_ (ctx Γ₁) (reg C X ⊗ ctx Γ₂) R.State).hom ≫ (ctx Γ₁ ◁ (α_ (reg C X) (ctx Γ₂) R.State).hom) =
      ((join Γ₁ Γ₂).inv ▷ R.State) ≫ (α_ (ctx Γ₁) (ctx Γ₂) R.State).hom ≫
        (ctx Γ₁ ◁ ((λ_ _).inv ≫ (Register.point x ▷ (ctx Γ₂ ⊗ R.State)))) := by
    simp only [intro, comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc (split Γ₁ (reg C X) Γ₂).inv, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
    monoidal
  rw [e, ← Register.comp_case, ← Register.comp_case, Register.case_point]
  simp

end run

end ACLang
