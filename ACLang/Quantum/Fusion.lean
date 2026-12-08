/-
# Flat hybrid fusion, classical lifting, and port-wise simulation

Fuses any parallel pair (`par`), stacked converter (`stack`), converter beside passed ports (`besideL`,
`besideR`), or classical resource (`ofClassical`) into ONE flat `HSystem` of state
`reg (S₁ × S₂) ⊗ (Q₁ ⊗ Q₂)` — always tensor depth 2, zero `eqToHom`, zero `Vals.split` — and provides
`homOn_of_ports` / `hom_of_ports` to prove simulations per port directly on plain Lean state values.
-/
import ACLang.Quantum.Hybrid
import ACLang.Target.Eff.Basic
import AC.System.Par

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory BraidedCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- Simplification of restricting a resource along `QIface.sumRelabel` at `.inl`. -/
@[simp] theorem restrict_sumRelabel_inl {I J : QIface C} (R : AC.Resource (I.sum J).iface) (i : I.Port) :
    (R.restrict (QIface.sumRelabel I J)).step (.inl i) = R.step (.inl i) := by
  change eqToHom rfl ▷ R.State ≫ R.step (.inl i) ≫ eqToHom rfl ▷ R.State = R.step (.inl i)
  simp

/-- Simplification of restricting a resource along `QIface.sumRelabel` at `.inr`. -/
@[simp] theorem restrict_sumRelabel_inr {I J : QIface C} (R : AC.Resource (I.sum J).iface) (j : J.Port) :
    (R.restrict (QIface.sumRelabel I J)).step (.inr j) = R.step (.inr j) := by
  change eqToHom rfl ▷ R.State ≫ R.step (.inr j) ≫ eqToHom rfl ▷ R.State = R.step (.inr j)
  simp

/-! ## Packing, unpacking, and double-pinched extensionality -/

/-- Unpack one paired register `reg (S₁ × S₂) ⊗ (Q₁ ⊗ Q₂)` into `(reg S₁ ⊗ Q₁) ⊗ (reg S₂ ⊗ Q₂)`. -/
def unpackState (S₁ : Type) [CanHold C S₁] (Q₁ : C) (S₂ : Type) [CanHold C S₂] (Q₂ : C) :
    AC.reg C (S₁ × S₂) ⊗ (Q₁ ⊗ Q₂) ⟶ (AC.reg C S₁ ⊗ Q₁) ⊗ (AC.reg C S₂ ⊗ Q₂) :=
  readP (Q₁ ⊗ Q₂) _ fun s => writeP s.1 Q₁ ⊗ₘ writeP s.2 Q₂

@[simp, reassoc]
theorem writeP_unpackState {S₁ S₂ : Type} [CanHold C S₁] [CanHold C S₂] (Q₁ Q₂ : C) (s₁ : S₁) (s₂ : S₂) :
    writeP (s₁, s₂) (Q₁ ⊗ Q₂) ≫ unpackState S₁ Q₁ S₂ Q₂ = writeP s₁ Q₁ ⊗ₘ writeP s₂ Q₂ :=
  writeP_readP (s₁, s₂) (Q₁ ⊗ Q₂) _ _

/-- Applying `readP` on the right factor of a written input-and-state pair evaluates `h s`. -/
@[simp, reassoc]
theorem writeQ_tensor_readP {X S : Type} [CanHold C X] [CanHold C S] (q : Option C) (Q D : C)
    (x : X) (s : S) (h : S → (Q ⟶ D)) :
    (writeQ x q ⊗ₘ writeP s Q) ≫ (packQ (C := C) X q ◁ readP Q D h) =
      writeQ x q ⊗ₘ h s := by
  rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, writeP_readP, ← tensorHom_def]

/-- Double-pinched extensionality on `packQ X q ⊗ (reg S ⊗ Q)`: two morphisms that absorb both the
input pinch `pinQ X q` and the state pinch `pinReg S Q` are equal once they agree on all written `(x, s)`. -/
theorem step_written_ext {X S : Type} [CanHold C X] [CanHold C S] (q : Option C) (Q D : C)
    (f g : packQ (C := C) X q ⊗ (AC.reg C S ⊗ Q) ⟶ D)
    (hf1 : (pinQ (C := C) X q ▷ (AC.reg C S ⊗ Q)) ≫ f = f)
    (hg1 : (pinQ (C := C) X q ▷ (AC.reg C S ⊗ Q)) ≫ g = g)
    (hf2 : (packQ (C := C) X q ◁ pinReg S Q) ≫ f = f)
    (hg2 : (packQ (C := C) X q ◁ pinReg S Q) ≫ g = g)
    (h : ∀ x s, (writeQ x q ⊗ₘ writeP s Q) ≫ f = (writeQ x q ⊗ₘ writeP s Q) ≫ g) : f = g := by
  refine whiskerLeft_pinReg_ext (C := C) (packQ (C := C) X q) Q D f g hf2 hg2 fun s => ?_
  let qIn := qObj q
  have hpin : ∀ (m : packQ (C := C) X q ⊗ (AC.reg C S ⊗ Q) ⟶ D),
      (pinQ (C := C) X q ▷ (AC.reg C S ⊗ Q)) ≫ m = m →
      (pinQ (C := C) X q ▷ Q) ≫ (packQ (C := C) X q ◁ writeP s Q) ≫ m =
        (packQ (C := C) X q ◁ writeP s Q) ≫ m := by
    intro m hm
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, hm]
  have hf' := hpin f hf1
  have hg' := hpin g hg1
  have hL : ∀ (m : packQ (C := C) X q ⊗ Q ⟶ D),
      (pinQ (C := C) X q ▷ Q) ≫ m =
        AC.Register.case (L := 𝟙_ C) (R := qIn ⊗ Q)
          (((packQIso X q).hom ▷ Q) ≫ (α_ (AC.reg C X) qIn Q).hom ≫ (λ_ _).inv)
          (fun x => (λ_ (qIn ⊗ Q)).hom ≫ (writeQ x q ▷ Q) ≫ m) := by
    intro m
    unfold pinQ pinReg readP
    simp only [comp_whiskerRight, Category.assoc]
    rw [AC.Register.case_whiskerRight, AC.Register.case_comp, AC.Register.comp_case]
    have hpre : ((λ_ (AC.reg C X ⊗ qIn)).inv ▷ Q) ≫ (α_ (𝟙_ C) (AC.reg C X ⊗ qIn) Q).hom ≫
        (𝟙_ C ◁ (α_ (AC.reg C X) qIn Q).hom) = (α_ (AC.reg C X) qIn Q).hom ≫ (λ_ _).inv := by
      monoidal
    rw [hpre]
    congr 1; funext x
    simp only [Category.assoc, comp_whiskerRight, writeQ]
    have : (α_ (𝟙_ C) qIn Q).inv ≫ ((λ_ qIn).hom ▷ Q) = (λ_ (qIn ⊗ Q)).hom := by monoidal
    rw [reassoc_of% this]
  rw [← hf', ← hg', hL, hL]
  congr 1; funext x
  simp_rw [← Category.assoc (writeQ x q ▷ Q), ← tensorHom_def]
  exact congrArg ((λ_ (qIn ⊗ Q)).hom ≫ ·) (h x s)

/-! ## Interpreting `HProg` against a closed `HSystem` -/

namespace HProg

variable {I : QIface C}

/-- **Answer every question of `c` using `R`** (zero `eqToHom`!). -/
def interp (R : HSystem (QIface.empty (C := C)) I) {Q₁ Q₂ : C} {α : Type} :
    HProg I Q₁ Q₂ α → R.S → HProg (QIface.empty (C := C)) (Q₁ ⊗ R.Q) (Q₂ ⊗ R.Q) (α × R.S)
  | .pure a, sr => .pure (a, sr)
  | .map f k, sr => .map (f ▷ R.Q) (k.interp R sr)
  | .meas X hX f k, sr =>
      .meas X hX ((f ▷ R.Q) ≫ (α_ _ _ R.Q).hom ≫ (_ ◁ (α_ _ _ R.Q).hom))
        fun x => .map (α_ _ _ R.Q).inv ((k x).interp R sr)
  | .draw X fX nX hX k, sr => .draw X fX nX hX fun x => (k x).interp R sr
  | .ask j q pre k, sr =>
      .map ((pre ▷ R.Q) ≫ (α_ _ (I.qInObj j) R.Q).hom) <|
        ((R.handle j q sr).whiskerL _).bind fun r =>
          .map (α_ _ (I.qOutObj j) R.Q).inv ((k r.1).interp R r.2)

set_option linter.style.haveILetI false in
/-- **Fundamental theorem of flat hybrid fusion**: running `c.toProg g` against `R.res` starting from
written state `sr` is evaluating `c.interp R sr`. -/
theorem run_toProg_interp (R : HSystem (QIface.empty (C := C)) I) {Q₁ Q₂ D : C} {α : Type}
    (c : HProg I Q₁ Q₂ α) (g : α → (Q₂ ⟶ D)) (sr : R.S) :
    (Q₁ ◁ writeP sr R.Q) ≫ AC.run R.res (c.toProg g) =
      (c.interp R sr).eval fun r => (g r.1 ▷ R.Q) ≫ (D ◁ writeP r.2 R.Q) := by
  induction c generalizing sr with
  | pure a =>
    simp only [toProg, toProgK, interp, eval_pure, AC.run]
    rw [whisker_exchange]
  | map f k ih =>
    change ( _ ◁ writeP sr R.Q) ≫ AC.run R.res ((k.toProg g).precomp f) = _
    simp only [interp, eval_map, AC.run_precomp]
    rw [whisker_exchange_assoc, ih g sr]
  | meas X hX f k ih =>
    rename_i Qm Lm Rm Qm3 _
    have := hX
    change (Qm ◁ writeP sr R.Q) ≫ AC.run R.res (AC.Prog.case X Lm Rm f fun x => (k x).toProg g) = _
    simp only [interp, eval_meas, AC.run]
    rw [AC.Register.comp_case]
    have e : (Qm ◁ writeP sr R.Q) ≫ (f ▷ (AC.reg C R.S ⊗ R.Q)) ≫ (α_ Lm (AC.reg C X ⊗ Rm) (AC.reg C R.S ⊗ R.Q)).hom ≫
        (Lm ◁ (α_ (AC.reg C X) Rm (AC.reg C R.S ⊗ R.Q)).hom) =
        ((f ▷ R.Q) ≫ (α_ Lm (AC.reg C X ⊗ Rm) R.Q).hom ≫ (Lm ◁ (α_ (AC.reg C X) Rm R.Q).hom)) ≫
        (𝟙 Lm ⊗ₘ (AC.reg C X ◁ (Rm ◁ writeP sr R.Q))) := by
      simp only [id_tensorHom, Category.assoc]
      rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
        associator_naturality_right, MonoidalCategory.whiskerLeft_comp]
    rw [e, AC.Register.case_context]
    congr 1; funext x
    simp only [id_tensorHom, eval_map]
    rw [associator_inv_naturality_right_assoc, ih x g sr]
  | draw X fX nX hX k ih =>
    rename_i Qd Qd2 _
    letI : Fintype X := fX; letI : Nonempty X := nX; letI : CanHold C X := hX
    simp only [toProg, toProgK, interp, eval_draw, AC.run, AC.run_precomp, sample, sampleWith]
    rw [AC.Register.comp_case]
    have e : (Qd ◁ writeP sr R.Q) ≫
        (((λ_ Qd).inv ≫ (@Uniform.unif C _ _ _ _ X _ _ _ (CanHold.uniform X) ▷ Qd) ≫ (λ_ (AC.reg C X ⊗ Qd)).inv) ▷
          (AC.reg C R.S ⊗ R.Q)) ≫
        (α_ (𝟙_ C) (AC.reg C X ⊗ Qd) (AC.reg C R.S ⊗ R.Q)).hom ≫
        (𝟙_ C ◁ (α_ (AC.reg C X) Qd (AC.reg C R.S ⊗ R.Q)).hom) =
        ((λ_ (Qd ⊗ R.Q)).inv ≫ (@Uniform.unif C _ _ _ _ X _ _ _ (CanHold.uniform X) ▷ (Qd ⊗ R.Q)) ≫
          (λ_ (AC.reg C X ⊗ (Qd ⊗ R.Q))).inv) ≫
        (𝟙 (𝟙_ C) ⊗ₘ (AC.reg C X ◁ (Qd ◁ writeP sr R.Q))) := by
      simp only [id_tensorHom, comp_whiskerRight, Category.assoc]
      rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
        associator_naturality_right, MonoidalCategory.whiskerLeft_comp]
      have h1 : (λ_ Qd).inv ▷ R.Q ≫ (@Uniform.unif C _ _ _ _ X _ _ _ (CanHold.uniform X) ▷ Qd) ▷ R.Q ≫
          (λ_ (AC.reg C X ⊗ Qd)).inv ▷ R.Q ≫
          (α_ (𝟙_ C) (AC.reg C X ⊗ Qd) R.Q).hom ≫ (𝟙_ C ◁ (α_ (AC.reg C X) Qd R.Q).hom) =
          (λ_ (Qd ⊗ R.Q)).inv ≫ (@Uniform.unif C _ _ _ _ X _ _ _ (CanHold.uniform X) ▷ (Qd ⊗ R.Q)) ≫
            (λ_ (AC.reg C X ⊗ (Qd ⊗ R.Q))).inv := by
        have hu : (@Uniform.unif C _ _ _ _ X _ _ _ (CanHold.uniform X) ▷ Qd) ▷ R.Q ≫ (α_ (AC.reg C X) Qd R.Q).hom =
            (α_ (𝟙_ C) Qd R.Q).hom ≫ (@Uniform.unif C _ _ _ _ X _ _ _ (CanHold.uniform X) ▷ (Qd ⊗ R.Q)) := by
          rw [associator_naturality_left]
        have hl1 : (λ_ Qd).inv ▷ R.Q ≫ (α_ (𝟙_ C) Qd R.Q).hom = (λ_ (Qd ⊗ R.Q)).inv := by monoidal
        have hl2 : (λ_ (AC.reg C X ⊗ Qd)).inv ▷ R.Q ≫ (α_ (𝟙_ C) (AC.reg C X ⊗ Qd) R.Q).hom ≫
            (𝟙_ C ◁ (α_ (AC.reg C X) Qd R.Q).hom) =
            (α_ (AC.reg C X) Qd R.Q).hom ≫ (λ_ (AC.reg C X ⊗ (Qd ⊗ R.Q))).inv := by monoidal
        rw [hl2, reassoc_of% hu, reassoc_of% hl1]
      rw [← Category.assoc _ _ (𝟙_ C ◁ (AC.reg C X ◁ (Qd ◁ writeP sr R.Q))),
        ← Category.assoc _ _ (𝟙_ C ◁ (AC.reg C X ◁ (Qd ◁ writeP sr R.Q))),
        ← Category.assoc _ _ (𝟙_ C ◁ (AC.reg C X ◁ (Qd ◁ writeP sr R.Q))),
        ← Category.assoc _ _ (𝟙_ C ◁ (AC.reg C X ◁ (Qd ◁ writeP sr R.Q)))]
      simp only [Category.assoc] at h1 ⊢
      rw [reassoc_of% h1]
    rw [e, AC.Register.case_context]
    congr 1; funext x
    simp only [id_tensorHom]
    have h4 : (𝟙_ C ◁ (Qd ◁ writeP sr R.Q)) ≫ (α_ (𝟙_ C) Qd (AC.reg C R.S ⊗ R.Q)).inv ≫
        ((λ_ Qd).hom ▷ (AC.reg C R.S ⊗ R.Q)) = (λ_ (Qd ⊗ R.Q)).hom ≫ (Qd ◁ writeP sr R.Q) := by
      have : (α_ (𝟙_ C) Qd (AC.reg C R.S ⊗ R.Q)).inv ≫ ((λ_ Qd).hom ▷ (AC.reg C R.S ⊗ R.Q)) =
          (λ_ (Qd ⊗ (AC.reg C R.S ⊗ R.Q))).hom := by monoidal
      rw [this, leftUnitor_naturality]
    rw [reassoc_of% h4]
    exact congrArg ((λ_ (Qd ⊗ R.Q)).hom ≫ ·) (ih x g sr)
  | ask j q pre k ih =>
    rename_i Qa1 Qa2 Qa3 _
    change (Qa1 ◁ writeP sr R.Q) ≫ AC.run R.res
      (.call j Qa2 (pre ≫ (Qa2 ◁ writeQ q (I.qIn j)))
        (AC.Prog.case (I.A j) Qa2 (I.qOutObj j) (Qa2 ◁ (packQIso (I.A j) (I.qOut j)).hom) fun a => (k a).toProg g)) = _
    simp only [interp, eval_map, eval_bind, AC.run, Category.assoc]
    rw [whisker_exchange_assoc]
    have h1 : ((pre ≫ (Qa2 ◁ writeQ q (I.qIn j))) ▷ R.Q) ≫ ((Qa2 ⊗ I.iface.In j) ◁ writeP sr R.Q) ≫
        (α_ Qa2 (I.iface.In j) (AC.reg C R.S ⊗ R.Q)).hom ≫ (Qa2 ◁ R.stepM j) =
        (pre ▷ R.Q) ≫ (α_ Qa2 (I.qInObj j) R.Q).hom ≫
        (Qa2 ◁ ((writeQ q (I.qIn j) ⊗ₘ writeP sr R.Q) ≫ R.stepM j)) := by
      simp only [comp_whiskerRight, Category.assoc]
      rw [associator_naturality_right_assoc, associator_naturality_middle_assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, tensorHom_def, Category.assoc]
    rw [reassoc_of% h1, HSystem.step_written, ← eval_whiskerL, eval_comp]
    refine congrArg ((pre ▷ R.Q) ≫ ·) (congrArg ((α_ Qa2 (I.qInObj j) R.Q).hom ≫ ·)
      (congrArg (HProg.eval _) (funext fun r => ?_)))
    have h2 : (Qa2 ◁ (writeQ r.1 (I.qOut j) ⊗ₘ writeP r.2 R.Q)) ≫
        (α_ Qa2 (I.iface.Out j) (AC.reg C R.S ⊗ R.Q)).inv ≫
        AC.Register.case (L := Qa2) (R := I.qOutObj j ⊗ (AC.reg C R.S ⊗ R.Q))
          (((Qa2 ◁ (packQIso (I.A j) (I.qOut j)).hom) ▷ (AC.reg C R.S ⊗ R.Q)) ≫
            (α_ Qa2 (AC.reg C (I.A j) ⊗ I.qOutObj j) (AC.reg C R.S ⊗ R.Q)).hom ≫
            (Qa2 ◁ (α_ (AC.reg C (I.A j)) (I.qOutObj j) (AC.reg C R.S ⊗ R.Q)).hom))
          (fun a => (α_ Qa2 (I.qOutObj j) (AC.reg C R.S ⊗ R.Q)).inv ≫ AC.run R.res ((k a).toProg g)) =
        (α_ Qa2 (I.qOutObj j) R.Q).inv ≫ ((Qa2 ⊗ I.qOutObj j) ◁ writeP r.2 R.Q) ≫
          AC.run R.res ((k r.1).toProg g) := by
      rw [AC.Register.comp_case, AC.Register.comp_case]
      have e : (Qa2 ◁ (writeQ r.1 (I.qOut j) ⊗ₘ writeP r.2 R.Q)) ≫
          (α_ Qa2 (I.iface.Out j) (AC.reg C R.S ⊗ R.Q)).inv ≫
          ((Qa2 ◁ (packQIso (I.A j) (I.qOut j)).hom) ▷ (AC.reg C R.S ⊗ R.Q)) ≫
          (α_ Qa2 (AC.reg C (I.A j) ⊗ I.qOutObj j) (AC.reg C R.S ⊗ R.Q)).hom ≫
          (Qa2 ◁ (α_ (AC.reg C (I.A j)) (I.qOutObj j) (AC.reg C R.S ⊗ R.Q)).hom) =
          (Qa2 ◁ (I.qOutObj j ◁ writeP r.2 R.Q)) ≫
            (Qa2 ◁ ((λ_ (I.qOutObj j ⊗ (AC.reg C R.S ⊗ R.Q))).inv ≫
              (AC.Register.point r.1 ▷ (I.qOutObj j ⊗ (AC.reg C R.S ⊗ R.Q))))) := by
        rw [← associator_inv_naturality_middle_assoc, Iso.inv_hom_id_assoc,
          ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
        have hw : (writeQ r.1 (I.qOut j) ⊗ₘ writeP r.2 R.Q) ≫
            ((packQIso (I.A j) (I.qOut j)).hom ▷ (AC.reg C R.S ⊗ R.Q)) =
            writeP r.1 (I.qOutObj j) ⊗ₘ writeP r.2 R.Q := by
          rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, writeQ_packQIso_hom, ← tensorHom_def']
        rw [reassoc_of% hw]
        unfold writeP
        rw [tensorHom_def']
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        monoidal
      rw [e, ← AC.Register.comp_case, AC.Register.case_point, ← associator_inv_naturality_right_assoc]
    rw [h2, ih r.1 g r.2]

end HProg

/-! ## Lifting classical `Eff` into `HProg` -/

/-- Any classical field list `Vals Ts` can be held in one classical register. -/
instance canHoldVals : (Ts : List (RegTy C)) → CanHold C (Vals Ts)
  | [] => CanHold.ofEquiv (C := C) ⟨fun _ => (), fun _ => PUnit.unit, fun _ => rfl, fun _ => rfl⟩
  | T :: Ts =>
      letI := T.can
      letI := canHoldVals Ts
      inferInstance

/-- Lift closed classical code `Eff CIface.empty α` into a closed `HProg QIface.empty`. -/
def HProg.ofEffEmpty {α : Type} : Eff (CIface.empty (C := C)) α → HProg (QIface.empty (C := C)) (𝟙_ C) (𝟙_ C) α
  | .pure a => .pure a
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k => .draw X inferInstance inferInstance inferInstance fun x => ofEffEmpty (k x)
  | .ask i _ _ => i.elim

/-- Lift classical code `Eff I α` into a flat hybrid program on `QIface.ofCIface I`. -/
def HProg.ofEff {I : CIface C} {α : Type} : Eff I α → HProg (QIface.ofCIface I) (𝟙_ C) (𝟙_ C) α
  | .pure a => .pure a
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k => .draw X inferInstance inferInstance inferInstance fun x => ofEff (k x)
  | .ask i q k => .ask i q (λ_ (𝟙_ C)).inv fun a => .map (λ_ (𝟙_ C)).hom (ofEff (k a))

theorem HProg.eval_ofEffEmpty {α : Type} {D : C} (c : Eff (CIface.empty (C := C)) α) (g : α → (𝟙_ C ⟶ D)) :
    (HProg.ofEffEmpty c).eval g = (c.toProg (Γ := []) fun a => .ret (g a)).close := by
  have hpre : ∀ {A' A B : C} (f : A' ⟶ A) (p : AC.Prog (CIface.empty (C := C)).iface A B),
      (p.precomp f).close = f ≫ p.close := by
    intro A' A B f p; cases p with
    | ret m => rfl
    | call i => exact i.elim
    | case X L R m k => simp [AC.Prog.precomp, AC.Prog.close, AC.Register.comp_case]
  induction c with
  | pure a => rfl
  | draw X k ih =>
    simp only [ofEffEmpty, eval_draw, Eff.toProg, sampleAt, sample, sampleWith, hpre, AC.Prog.close,
      caseAt, intro, split, join, appendIso, ctx, AC.Register.comp_case, Category.assoc]
    congr 1
    · simp only [Iso.symm_hom, Iso.symm_inv]
      rw [leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, Category.assoc]
    · funext x
      rw [ih x]
      rfl
  | ask i => exact i.elim

/-! ## Fusing flat hybrid systems (`par`, `stack`, `besideL`, `besideR`, `mapQ`, `relabel`, `ofClassical`) -/

namespace HSystem

variable {I J K : QIface C}

/-- Helper: fused initial state unpacks to the tensor of the two initial states. -/
theorem init_pair_unpack {S₁ S₂ : Type} [CanHold C S₁] [CanHold C S₂] {Q₁ Q₂ : C}
    (i₁ : HProg (QIface.empty (C := C)) (𝟙_ C) Q₁ S₁) (i₂ : HProg (QIface.empty (C := C)) (𝟙_ C) Q₂ S₂) :
    (HProg.map (λ_ (𝟙_ C)).inv
      ((i₁.whiskerR (𝟙_ C)).bind fun s₁ => (i₂.whiskerL Q₁).bind fun s₂ => .pure (s₁, s₂))).eval
        (fun s => writeP s (Q₁ ⊗ Q₂)) ≫ unpackState S₁ Q₁ S₂ Q₂ =
      (λ_ (𝟙_ C)).inv ≫ (i₁.eval (fun s₁ => writeP s₁ Q₁) ⊗ₘ i₂.eval (fun s₂ => writeP s₂ Q₂)) := by
  rw [HProg.eval_comp]
  simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure, writeP_unpackState]
  have h2 : ∀ s₁, (i₂.whiskerL Q₁).eval (fun s₂ => writeP s₁ Q₁ ⊗ₘ writeP s₂ Q₂) =
      (writeP s₁ Q₁ ▷ 𝟙_ C) ≫ ((AC.reg C S₁ ⊗ Q₁) ◁ i₂.eval (fun s₂ => writeP s₂ Q₂)) := by
    intro s₁
    have e : (fun s₂ => writeP s₁ Q₁ ⊗ₘ writeP s₂ Q₂) =
        fun s₂ => (Q₁ ◁ writeP s₂ Q₂) ≫ (writeP s₁ Q₁ ▷ (AC.reg C S₂ ⊗ Q₂)) := by
      funext s₂; rw [tensorHom_def']
    rw [e, ← HProg.eval_comp, HProg.eval_whiskerL, whisker_exchange]
  simp_rw [h2]
  rw [← HProg.eval_comp, HProg.eval_whiskerR, ← tensorHom_def]

/-- **Two closed `HSystem`s side by side**, fused into one flat `HSystem` (matching `AC.Resource.par`:
`R'` on the left of the state). -/
@[reducible] def par (R : HSystem (QIface.empty (C := C)) I) (R' : HSystem (QIface.empty (C := C)) J) :
    HSystem (QIface.empty (C := C)) (I.sum J) where
  S := R'.S × R.S
  canS := inferInstance
  Q := R'.Q ⊗ R.Q
  init :=
    .map (λ_ (𝟙_ C)).inv <|
      (R'.init.whiskerR (𝟙_ C)).bind fun s' =>
        (R.init.whiskerL R'.Q).bind fun s =>
          .pure (s', s)
  handle
    | .inl i, q, (s', s) =>
        .map ((α_ (I.qInObj i) R'.Q R.Q).inv ≫ ((β_ (I.qInObj i) R'.Q).hom ▷ R.Q) ≫
            (α_ R'.Q (I.qInObj i) R.Q).hom) <|
          ((R.handle i q s).whiskerL R'.Q).bind fun r =>
            .map ((α_ R'.Q (I.qOutObj i) R.Q).inv ≫ ((β_ (I.qOutObj i) R'.Q).inv ▷ R.Q) ≫
                (α_ (I.qOutObj i) R'.Q R.Q).hom) <|
              .pure (r.1, (s', r.2))
    | .inr j, q, (s', s) =>
        .map (α_ (J.qInObj j) R'.Q R.Q).inv <|
          ((R'.handle j q s').whiskerR R.Q).bind fun r =>
            .map (α_ (J.qOutObj j) R'.Q R.Q).hom <|
              .pure (r.1, (r.2, s))

omit [Model C] [Classical C] in
private theorem braid_write_hom {A₁ A₂ B₁ B₂ D₁ D₂ : C} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) (h : D₁ ⟶ D₂) :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ (α_ A₂ B₂ D₂).inv ≫ ((β_ A₂ B₂).hom ▷ D₂) ≫ (α_ B₂ A₂ D₂).hom =
      ((α_ A₁ B₁ D₁).inv ≫ ((β_ A₁ B₁).hom ▷ D₁) ≫ (α_ B₁ A₁ D₁).hom) ≫
        (B₁ ◁ (f ⊗ₘ h)) ≫ (g ▷ (A₂ ⊗ D₂)) := by
  rw [associator_inv_naturality_assoc, tensorHom_def'_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality, comp_whiskerRight_assoc,
    whisker_exchange_assoc, ← tensorHom_def'_assoc, associator_naturality]
  simp only [tensorHom_def', Category.assoc, MonoidalCategory.whiskerLeft_comp]

omit [Model C] [Classical C] in
private theorem braid_write_inv {A₁ A₂ B₁ B₂ D₁ D₂ : C} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) (h : D₁ ⟶ D₂) :
    (α_ B₁ A₁ D₁).inv ≫ ((β_ A₁ B₁).inv ▷ D₁) ≫ (α_ A₁ B₁ D₁).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) =
      (B₁ ◁ (f ⊗ₘ h)) ≫ (g ▷ (A₂ ⊗ D₂)) ≫ (α_ B₂ A₂ D₂).inv ≫ ((β_ A₂ B₂).inv ▷ D₂) ≫ (α_ A₂ B₂ D₂).hom := by
  rw [← tensorHom_def'_assoc, associator_inv_naturality_assoc, tensorHom_def'_assoc,
    ← comp_whiskerRight_assoc, BraidedCategory.braiding_inv_naturality, comp_whiskerRight_assoc,
    whisker_exchange_assoc, ← tensorHom_def'_assoc, associator_naturality]

/-- **The fused parallel `HSystem` simulates `AC.Resource.par R.res R'.res`** via `unpackState`. -/
def parHom (R : HSystem (QIface.empty (C := C)) I) (R' : HSystem (QIface.empty (C := C)) J) :
    Resource.Hom ((par R R').res.restrict (QIface.sumRelabel I J)) (Resource.par R.res R'.res) where
  h := unpackState R'.S R'.Q R.S R.Q
  init := init_pair_unpack R'.init R.init
  step j := by
    rcases j with i | j
    · rw [restrict_sumRelabel_inl]
      show (par R R').stepM (.inl i) ≫ (I.iface.Out i ◁ unpackState R'.S R'.Q R.S R.Q) =
        (I.iface.In i ◁ unpackState R'.S R'.Q R.S R.Q) ≫ (Resource.par R.res R'.res).step (.inl i)
      refine step_written_ext (C := C) (S := R'.S × R.S) (I.qIn i) (R'.Q ⊗ R.Q) _ _ _ ?_ ?_ ?_ ?_ fun q ⟨s', s⟩ => ?_
      · exact (reassoc_of% ((par R R').pin_in_step (.inl i))) _
      · rw [← whisker_exchange_assoc]
        have hbraid : (pinQ (C := C) (I.Q i) (I.qIn i) ▷ ((AC.reg C R'.S ⊗ R'.Q) ⊗ (AC.reg C R.S ⊗ R.Q))) ≫
            (α_ _ (AC.reg C R'.S ⊗ R'.Q) (AC.reg C R.S ⊗ R.Q)).inv ≫
            ((β_ (I.iface.In i) (AC.reg C R'.S ⊗ R'.Q)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
            (α_ (AC.reg C R'.S ⊗ R'.Q) (I.iface.In i) (AC.reg C R.S ⊗ R.Q)).hom ≫
            ((AC.reg C R'.S ⊗ R'.Q) ◁ R.stepM i) =
            (α_ _ (AC.reg C R'.S ⊗ R'.Q) (AC.reg C R.S ⊗ R.Q)).inv ≫
            ((β_ (I.iface.In i) (AC.reg C R'.S ⊗ R'.Q)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
            (α_ (AC.reg C R'.S ⊗ R'.Q) (I.iface.In i) (AC.reg C R.S ⊗ R.Q)).hom ≫
            ((AC.reg C R'.S ⊗ R'.Q) ◁ R.stepM i) := by
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
            BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
            associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, R.pin_in_step i]
        dsimp only [Resource.par]
        rw [reassoc_of% hbraid]
      · exact (reassoc_of% ((par R R').pin_step (.inl i))) _
      · rw [← MonoidalCategory.whiskerLeft_comp_assoc, unpackState, pinReg_readP]
      · rw [reassoc_of% ((par R R').step_written (.inl i) q (s', s)), HProg.eval_comp]
        simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
        have hstep : (writeQ q (I.qIn i) ⊗ₘ writeP (s', s) (R'.Q ⊗ R.Q)) ≫
            (I.iface.In i ◁ unpackState R'.S R'.Q R.S R.Q) ≫ (Resource.par R.res R'.res).step (.inl i) =
            ((α_ (I.qInObj i) R'.Q R.Q).inv ≫ ((β_ (I.qInObj i) R'.Q).hom ▷ R.Q) ≫
              (α_ R'.Q (I.qInObj i) R.Q).hom) ≫
            (R'.Q ◁ ((writeQ q (I.qIn i) ⊗ₘ writeP s R.Q) ≫ R.stepM i)) ≫
            (writeP s' R'.Q ▷ (I.iface.Out i ⊗ (AC.reg C R.S ⊗ R.Q))) ≫
            (α_ (AC.reg C R'.S ⊗ R'.Q) (I.iface.Out i) (AC.reg C R.S ⊗ R.Q)).inv ≫
            ((β_ (I.iface.Out i) (AC.reg C R'.S ⊗ R'.Q)).inv ▷ (AC.reg C R.S ⊗ R.Q)) ≫
            (α_ (I.iface.Out i) (AC.reg C R'.S ⊗ R'.Q) (AC.reg C R.S ⊗ R.Q)).hom := by
          simp only [Resource.par, Category.assoc]
          rw [unpackState, writeQ_tensor_readP_assoc,
            reassoc_of% (braid_write_hom (writeQ q (I.qIn i)) (writeP s' R'.Q) (writeP s R.Q)),
            ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
        rw [hstep, R.step_written i q s, ← HProg.eval_whiskerL]
        simp only [HProg.eval_comp, Category.assoc]
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (HProg.eval _) (funext fun r => ?_))))
        simp only [unpackState, writeQ_tensor_readP]
        exact braid_write_inv (writeQ r.1 (I.qOut i)) (writeP s' R'.Q) (writeP r.2 R.Q)
    · rw [restrict_sumRelabel_inr]
      show (par R R').stepM (.inr j) ≫ (J.iface.Out j ◁ unpackState R'.S R'.Q R.S R.Q) =
        (J.iface.In j ◁ unpackState R'.S R'.Q R.S R.Q) ≫ (Resource.par R.res R'.res).step (.inr j)
      refine step_written_ext (C := C) (S := R'.S × R.S) (J.qIn j) (R'.Q ⊗ R.Q) _ _ _ ?_ ?_ ?_ ?_ fun q ⟨s', s⟩ => ?_
      · exact (reassoc_of% ((par R R').pin_in_step (.inr j))) _
      · rw [← whisker_exchange_assoc]
        dsimp only [Resource.par]
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, R'.pin_in_step j]
      · exact (reassoc_of% ((par R R').pin_step (.inr j))) _
      · rw [← MonoidalCategory.whiskerLeft_comp_assoc, unpackState, pinReg_readP]
      · rw [reassoc_of% ((par R R').step_written (.inr j) q (s', s)), HProg.eval_comp]
        simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
        have hstep : (writeQ q (J.qIn j) ⊗ₘ writeP (s', s) (R'.Q ⊗ R.Q)) ≫
            (J.iface.In j ◁ unpackState R'.S R'.Q R.S R.Q) ≫ (Resource.par R.res R'.res).step (.inr j) =
            (α_ (J.qInObj j) R'.Q R.Q).inv ≫
            (((writeQ q (J.qIn j) ⊗ₘ writeP s' R'.Q) ≫ R'.stepM j) ▷ R.Q) ≫
            ((J.iface.Out j ⊗ (AC.reg C R'.S ⊗ R'.Q)) ◁ writeP s R.Q) ≫
            (α_ (J.iface.Out j) (AC.reg C R'.S ⊗ R'.Q) (AC.reg C R.S ⊗ R.Q)).hom := by
          simp only [Resource.par]
          rw [unpackState, writeQ_tensor_readP_assoc, associator_inv_naturality_assoc, tensorHom_def'_assoc,
            ← comp_whiskerRight_assoc, whisker_exchange_assoc]
        rw [hstep, R'.step_written j q s', ← HProg.eval_whiskerR]
        simp only [HProg.eval_comp]
        refine congrArg (_ ≫ ·) (congrArg (HProg.eval _) (funext fun r => ?_))
        simp only [unpackState, writeQ_tensor_readP]
        rw [← tensorHom_def_assoc, associator_naturality]

/-- **Stack a converter `Y : HSystem I J` onto a closed `R : HSystem .empty I`**, fused into one flat `HSystem`. -/
@[reducible] def stack (Y : HSystem I J) (R : HSystem (QIface.empty (C := C)) I) :
    HSystem (QIface.empty (C := C)) J where
  S := Y.S × R.S
  canS := inferInstance
  Q := Y.Q ⊗ R.Q
  init :=
    .map (λ_ (𝟙_ C)).inv <|
      (Y.init.whiskerR (𝟙_ C)).bind fun sy =>
        (R.init.whiskerL Y.Q).bind fun sr =>
          .pure (sy, sr)
  handle j q := fun (sy, sr) =>
    .map (α_ (J.qInObj j) Y.Q R.Q).inv <|
      ((Y.handle j q sy).interp R sr).bind fun r =>
        .map (α_ (J.qOutObj j) Y.Q R.Q).hom <|
          .pure (r.1.1, (r.1.2, r.2))

/-- Helper: `AC.attach Y.conv R`'s step at port `j` absorbs the input pinch `pinQ`. -/
theorem attach_pin_in (Y : HSystem I J) (R : AC.Resource I.iface) (j : J.Port) :
    (pinQ (C := C) (J.Q j) (J.qIn j) ▷ ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State)) ≫
      (AC.attach Y.conv R).step j = (AC.attach Y.conv R).step j := by
  simp only [AC.attach, conv, answer, AC.run]
  unfold pinQ pinReg readP
  simp only [comp_whiskerRight, Category.assoc]
  rw [AC.Register.case_whiskerRight, AC.Register.case_comp, AC.Register.comp_case]
  rw [AC.Register.case_iso_right _ (α_ (J.qInObj j) (AC.reg C Y.S ⊗ Y.Q) R.State).symm]
  have hpre' : (((packQIso (J.Q j) (J.qIn j)).hom ▷ ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State)) ≫
      ((λ_ (AC.reg C (J.Q j) ⊗ J.qInObj j)).inv ▷ ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State)) ≫
      (α_ (𝟙_ C) (AC.reg C (J.Q j) ⊗ J.qInObj j) ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State)).hom ≫
      (𝟙_ C ◁ (α_ (AC.reg C (J.Q j)) (J.qInObj j) ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State)).hom)) ≫
      (𝟙_ C ◁ (AC.reg C (J.Q j) ◁ (α_ (J.qInObj j) (AC.reg C Y.S ⊗ Y.Q) R.State).inv)) =
      (α_ (J.iface.In j) (AC.reg C Y.S ⊗ Y.Q) R.State).inv ≫
      ((((packQIso (J.Q j) (J.qIn j)).hom ▷ (AC.reg C Y.S ⊗ Y.Q)) ≫
        (α_ (AC.reg C (J.Q j)) (J.qInObj j) (AC.reg C Y.S ⊗ Y.Q)).hom ≫ (λ_ _).inv) ▷ R.State) ≫
      (α_ (𝟙_ C) _ R.State).hom ≫ (𝟙_ C ◁ (α_ (AC.reg C (J.Q j)) _ R.State).hom) := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [← associator_inv_naturality_left_assoc]
    congr 1; monoidal
  simp only [Category.assoc] at hpre' ⊢
  conv_lhs => rw [AC.Register.case_comp]
  change AC.Register.case
    ((packQIso (J.Q j) (J.qIn j)).hom ▷ ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State) ≫
      (λ_ (AC.reg C (J.Q j) ⊗ J.qInObj j)).inv ▷ ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State) ≫
      (α_ (𝟙_ C) (AC.reg C (J.Q j) ⊗ J.qInObj j) ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State)).hom ≫
      𝟙_ C ◁ (α_ (AC.reg C (J.Q j)) (J.qInObj j) ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State)).hom ≫
      𝟙_ C ◁ AC.reg C (J.Q j) ◁ (α_ (J.qInObj j) (AC.reg C Y.S ⊗ Y.Q) R.State).inv) _ = _
  rw [hpre']
  conv_rhs => rw [AC.Register.case_comp, AC.Register.comp_case]
  simp only [comp_whiskerRight, Category.assoc]
  congr 1; funext q'
  simp only [Iso.symm_inv]
  rw [AC.Register.case_comp,
    ← Category.assoc _ _ (AC.Register.case _ _),
    ← Category.assoc _ _ (AC.Register.case _ _),
    ← Category.assoc _ _ (AC.Register.case _ _),
    ← Category.assoc _ _ (AC.Register.case _ _),
    ← Category.assoc _ _ (AC.Register.case _ _),
    AC.Register.comp_case]
  have e : (𝟙_ C ◁ (α_ (J.qInObj j) (AC.reg C Y.S ⊗ Y.Q) R.State).hom) ≫
      (α_ (𝟙_ C) (J.qInObj j) ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State)).inv ≫
      (((λ_ (J.qInObj j)).hom ≫ writeP q' (J.qInObj j)) ▷ ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State)) ≫
      ((packQIso (J.Q j) (J.qIn j)).inv ▷ ((AC.reg C Y.S ⊗ Y.Q) ⊗ R.State)) ≫
      (α_ (J.iface.In j) (AC.reg C Y.S ⊗ Y.Q) R.State).inv ≫
      ((((packQIso (J.Q j) (J.qIn j)).hom ▷ (AC.reg C Y.S ⊗ Y.Q)) ≫
        (α_ (AC.reg C (J.Q j)) (J.qInObj j) (AC.reg C Y.S ⊗ Y.Q)).hom ≫ (λ_ _).inv) ▷ R.State) ≫
      (α_ (𝟙_ C) _ R.State).hom ≫ (𝟙_ C ◁ (α_ (AC.reg C (J.Q j)) _ R.State).hom) =
      (𝟙_ C ◁ ((λ_ _).inv ≫ (AC.Register.point q' ▷ ((J.qInObj j ⊗ (AC.reg C Y.S ⊗ Y.Q)) ⊗ R.State)))) := by
    simp only [comp_whiskerRight, Category.assoc]
    have hinv : ((packQIso (J.Q j) (J.qIn j)).inv ▷ (AC.reg C Y.S ⊗ Y.Q)) ▷ R.State ≫
        ((packQIso (J.Q j) (J.qIn j)).hom ▷ (AC.reg C Y.S ⊗ Y.Q)) ▷ R.State = 𝟙 _ := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight]
    rw [associator_inv_naturality_left_assoc, reassoc_of% hinv]
    unfold writeP; monoidal
  simp only [comp_whiskerRight, Category.assoc] at e ⊢
  rw [e, AC.Register.case_point, AC.Register.case_comp]
  simp only [Category.assoc]

/-- Helper: `AC.attach Y.conv R.res`'s step at port `j` from written `(q, sy, sr)` reduces to `HProg.interp`. -/
theorem attach_step_written (Y : HSystem I J) (R : HSystem (QIface.empty (C := C)) I)
    (j : J.Port) (q : J.Q j) (sy : Y.S) (sr : R.S) :
    (writeQ q (J.qIn j) ⊗ₘ (writeP sy Y.Q ⊗ₘ writeP sr R.Q)) ≫ (AC.attach Y.conv R.res).step j =
      (α_ (J.qInObj j) Y.Q R.Q).inv ≫
        ((Y.handle j q sy).interp R sr).eval fun r =>
          (α_ (J.qOutObj j) Y.Q R.Q).hom ≫ (writeQ r.1.1 (J.qOut j) ⊗ₘ (writeP r.1.2 Y.Q ⊗ₘ writeP r.2 R.Q)) := by
  simp only [AC.attach, conv, answer, AC.run]
  rw [AC.Register.case_comp, ← Category.assoc (writeQ q (J.qIn j) ⊗ₘ _), AC.Register.comp_case]
  have e1 : (writeQ q (J.qIn j) ⊗ₘ (writeP sy Y.Q ⊗ₘ writeP sr R.Q)) ≫
      (α_ (J.iface.In j) (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).inv ≫
      ((((packQIso (J.Q j) (J.qIn j)).hom ▷ (AC.reg C Y.S ⊗ Y.Q)) ≫
        (α_ (AC.reg C (J.Q j)) (J.qInObj j) (AC.reg C Y.S ⊗ Y.Q)).hom ≫ (λ_ _).inv) ▷ (AC.reg C R.S ⊗ R.Q)) ≫
      (α_ (𝟙_ C) _ (AC.reg C R.S ⊗ R.Q)).hom ≫ (𝟙_ C ◁ (α_ (AC.reg C (J.Q j)) _ (AC.reg C R.S ⊗ R.Q)).hom) =
      ((α_ (J.qInObj j) Y.Q R.Q).inv ≫ ((J.qInObj j ◁ writeP sy Y.Q) ▷ R.Q) ≫
        ((J.qInObj j ⊗ (AC.reg C Y.S ⊗ Y.Q)) ◁ writeP sr R.Q) ≫ (λ_ _).inv) ≫
      (𝟙_ C ◁ ((λ_ _).inv ≫ (AC.Register.point q ▷ ((J.qInObj j ⊗ (AC.reg C Y.S ⊗ Y.Q)) ⊗ (AC.reg C R.S ⊗ R.Q))))) := by
    simp only [comp_whiskerRight, Category.assoc]
    have hpack : (writeQ q (J.qIn j) ⊗ₘ (writeP sy Y.Q ⊗ₘ writeP sr R.Q)) ≫
        (α_ (J.iface.In j) (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).inv ≫
        (((packQIso (J.Q j) (J.qIn j)).hom ▷ (AC.reg C Y.S ⊗ Y.Q)) ▷ (AC.reg C R.S ⊗ R.Q)) =
        (writeP q (J.qInObj j) ⊗ₘ (writeP sy Y.Q ⊗ₘ writeP sr R.Q)) ≫
          (α_ (AC.reg C (J.Q j) ⊗ J.qInObj j) (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).inv := by
      rw [← associator_inv_naturality_left, ← Category.assoc]
      congr 1
      rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, writeQ_packQIso_hom, ← tensorHom_def']
    rw [reassoc_of% hpack]
    unfold writeP
    rw [tensorHom_def', tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal
  simp only [Category.assoc]
  rw [e1, ← AC.Register.comp_case, AC.Register.case_point]
  simp only [Category.assoc]
  rw [AC.Register.case_comp,
    ← Category.assoc _ _ (AC.Register.case _ _), ← Category.assoc _ _ (AC.Register.case _ _),
    ← Category.assoc _ _ (AC.Register.case _ _), ← Category.assoc _ _ (AC.Register.case _ _),
    AC.Register.comp_case]
  have e2 : ((J.qInObj j ◁ writeP sy Y.Q) ▷ R.Q) ≫ ((J.qInObj j ⊗ (AC.reg C Y.S ⊗ Y.Q)) ◁ writeP sr R.Q) ≫
      (λ_ _).inv ≫ (α_ (𝟙_ C) (J.qInObj j ⊗ (AC.reg C Y.S ⊗ Y.Q)) (AC.reg C R.S ⊗ R.Q)).inv ≫
      ((λ_ _).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫ (α_ (J.qInObj j) (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).hom ≫
      (J.qInObj j ◁ (α_ (AC.reg C Y.S) Y.Q (AC.reg C R.S ⊗ R.Q)).hom) =
      (((J.qInObj j ⊗ Y.Q) ◁ writeP sr R.Q) ≫ (α_ (J.qInObj j) Y.Q (AC.reg C R.S ⊗ R.Q)).hom) ≫
      (J.qInObj j ◁ ((λ_ _).inv ≫ (AC.Register.point sy ▷ (Y.Q ⊗ (AC.reg C R.S ⊗ R.Q))))) := by
    rw [← whisker_exchange_assoc]
    unfold writeP
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal
  simp only [Category.assoc]
  rw [e2, ← Category.assoc, ← AC.Register.comp_case, AC.Register.case_point]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((J.qInObj j ⊗ Y.Q) ◁ writeP sr R.Q),
    HProg.run_toProg_interp R (Y.handle j q sy) _ sr, HProg.eval_comp]
  congr 2; funext r
  simp only [Category.assoc]
  rw [← Category.assoc _ _ (α_ _ _ _).hom, ← tensorHom_def, ← associator_naturality]

/-- **The fused stack `stack Y R` simulates `AC.attach Y.conv R.res`** via `unpackState`. -/
def stackHom (Y : HSystem I J) (R : HSystem (QIface.empty (C := C)) I) :
    Resource.Hom (stack Y R).res (AC.attach Y.conv R.res) where
  h := unpackState Y.S Y.Q R.S R.Q
  init := by
    dsimp only [res, stack, initM, AC.attach, conv]
    rw [init_pair_unpack Y.init R.init, tensorHom_def']
  step j := by
    show (stack Y R).stepM j ≫ (J.iface.Out j ◁ unpackState Y.S Y.Q R.S R.Q) =
      (J.iface.In j ◁ unpackState Y.S Y.Q R.S R.Q) ≫ (AC.attach Y.conv R.res).step j
    refine step_written_ext (C := C) (J.qIn j) (Y.Q ⊗ R.Q) _ _ _ ?_ ?_ ?_ ?_ fun q ⟨sy, sr⟩ => ?_
    · rw [← Category.assoc, (stack Y R).pin_in_step j]
    · rw [← whisker_exchange_assoc]
      exact congrArg (J.iface.In j ◁ unpackState Y.S Y.Q R.S R.Q ≫ ·) (attach_pin_in Y R.res j)
    · rw [← Category.assoc, (stack Y R).pin_step j]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, unpackState, pinReg_readP]
    · rw [← Category.assoc, (stack Y R).step_written j q (sy, sr), HProg.eval_comp]
      simp only [stack, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      conv_rhs => rw [unpackState, writeQ_tensor_readP_assoc, attach_step_written]
      congr 2; funext r
      simp only [unpackState, writeQ_tensor_readP]

/-- **Restrict a closed `HSystem` along a `QRelabel`.** -/
@[reducible] def relabel (R : HSystem (QIface.empty (C := C)) I) (m : QRelabel I J) :
    HSystem (QIface.empty (C := C)) J where
  S := R.S
  canS := R.canS
  Q := R.Q
  init := R.init
  handle j q s :=
    .map (eqToHom (congrArg qObj (m.hqIn j).symm) ▷ R.Q) <|
      (R.handle (m.f j) (m.hQ j ▸ q) s).bind fun r =>
        .map (eqToHom (congrArg qObj (m.hqOut j)) ▷ R.Q) <|
          .pure (m.hA j ▸ r.1, r.2)

/-- `R.relabel m` is isomorphic to `R.res.restrict m.toRelabel` (literally via `Iso.refl`!). -/
def relabelIso (R : HSystem (QIface.empty (C := C)) I) (m : QRelabel I J) :
    Resource.Iso (R.relabel m).res (R.res.restrict m.toRelabel) where
  e := Iso.refl _
  init := by simp [Resource.restrict, res, relabel, initM]
  step j := by
    dsimp only [Resource.restrict, res, QRelabel.toRelabel]
    simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    refine step_written_ext (C := C) (S := R.S) (J.qIn j) R.Q _ _ _ ?_ ?_ ?_ ?_ fun q s => ?_
    · exact (R.relabel m).pin_in_step j
    · have hQ := m.hQ j; have hq := m.hqIn j
      have hpin : ∀ (X Y : Type) (hX : CanHold C X) (hY : CanHold C Y) (q₁ q₂ : Option C)
          (eX : Y = X) (eq : q₂ = q₁) (e : @packQ C _ _ _ _ _ X hX q₁ = @packQ C _ _ _ _ _ Y hY q₂),
          (@pinQ C _ _ _ _ _ X hX q₁ ▷ (AC.reg C R.S ⊗ R.Q)) ≫ (eqToHom e ▷ (AC.reg C R.S ⊗ R.Q)) =
            (eqToHom e ▷ (AC.reg C R.S ⊗ R.Q)) ≫ (@pinQ C _ _ _ _ _ Y hY q₂ ▷ (AC.reg C R.S ⊗ R.Q)) := by
        intro X Y hX hY q₁ q₂ eX eq e; subst eX; subst eq; simp
      rw [← Category.assoc, hpin _ _ (J.canQ j) (I.canQ (m.f j)) _ _ hQ hq (m.toRelabel.hIn j), Category.assoc,
        reassoc_of% (R.pin_in_step (m.f j))]
    · exact (R.relabel m).pin_step j
    · rw [whisker_exchange_assoc, reassoc_of% (R.pin_step (m.f j))]
    · rw [(R.relabel m).step_written j q s]
      simp only [relabel, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      have hQ := m.hQ j; have hq := m.hqIn j; have hA := m.hA j; have hqo := m.hqOut j
      have hwIn : ∀ (X Y : Type) (hX : CanHold C X) (hY : CanHold C Y) (q₁ q₂ : Option C)
          (eX : Y = X) (eq : q₂ = q₁) (e : @packQ C _ _ _ _ _ X hX q₁ = @packQ C _ _ _ _ _ Y hY q₂)
          (x : X),
          (@writeQ C _ _ _ _ _ X hX x q₁ ⊗ₘ writeP s R.Q) ≫ (eqToHom e ▷ (AC.reg C R.S ⊗ R.Q)) =
            (eqToHom (congrArg qObj eq.symm) ▷ R.Q) ≫ (@writeQ C _ _ _ _ _ Y hY (eX ▸ x) q₂ ⊗ₘ writeP s R.Q) := by
        intro X Y hX hY q₁ q₂ eX eq e x; subst eX; subst eq; simp
      have hwOut : ∀ (X Y : Type) (hX : CanHold C X) (hY : CanHold C Y) (q₁ q₂ : Option C)
          (eX : Y = X) (eq : q₂ = q₁) (e : @packQ C _ _ _ _ _ X hX q₁ = @packQ C _ _ _ _ _ Y hY q₂)
          (a : Y) (s' : R.S),
          (@writeQ C _ _ _ _ _ Y hY a q₂ ⊗ₘ writeP s' R.Q) ≫ (eqToHom e.symm ▷ (AC.reg C R.S ⊗ R.Q)) =
            (eqToHom (congrArg qObj eq) ▷ R.Q) ≫ (@writeQ C _ _ _ _ _ X hX (eX ▸ a) q₁ ⊗ₘ writeP s' R.Q) := by
        intro X Y hX hY q₁ q₂ eX eq e a s'; subst eX; subst eq; simp
      rw [← Category.assoc, hwIn _ _ (J.canQ j) (I.canQ (m.f j)) _ _ hQ hq (m.toRelabel.hIn j) q, Category.assoc,
        reassoc_of% (R.step_written (m.f j) (hQ ▸ q) s), HProg.eval_comp]
      congr 2; funext r
      exact (hwOut _ _ (J.canA j) (I.canA (m.f j)) _ _ hA hqo (m.toRelabel.hOut j) r.1 r.2).symm

/-- **Change the quantum state object of a closed `HSystem` along an isomorphism `e : R.Q ≅ Q'`**
(e.g. `𝟙_ C ⊗ Qubits n ≅ Qubits n` to keep quantum state depth 1!). -/
@[reducible] def mapQ (R : HSystem (QIface.empty (C := C)) J) {Q' : C} (e : R.Q ≅ Q') :
    HSystem (QIface.empty (C := C)) J where
  S := R.S
  canS := R.canS
  Q := Q'
  init := R.init.bind fun s => .map e.hom (.pure s)
  handle j q s :=
    .map (J.qInObj j ◁ e.inv) <|
      (R.handle j q s).bind fun r =>
        .map (J.qOutObj j ◁ e.hom) (.pure r)

/-- `mapQ` is an exact `Resource.Iso`. -/
def mapQIso (R : HSystem (QIface.empty (C := C)) J) {Q' : C} (e : R.Q ≅ Q') :
    Resource.Iso R.res (R.mapQ e).res where
  e := whiskerLeftIso (AC.reg C R.S) e
  init := by
    dsimp only [res, mapQ, initM]
    simp only [whiskerLeftIso_hom]
    rw [HProg.eval_comp]
    simp only [HProg.eval_bind, HProg.eval_map, HProg.eval_pure]
    congr 1; funext s
    unfold writeP
    rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
  step j := by
    dsimp only [res]
    simp only [whiskerLeftIso_hom]
    refine step_written_ext (C := C) (J.qIn j) R.Q _ _ _ ?_ ?_ ?_ ?_ fun q s => ?_
    · rw [← Category.assoc, R.pin_in_step j]
    · rw [← whisker_exchange_assoc, (R.mapQ e).pin_in_step j]
    · rw [← Category.assoc, R.pin_step j]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc]
      have hpin : pinReg R.S R.Q ≫ (AC.reg C R.S ◁ e.hom) = (AC.reg C R.S ◁ e.hom) ≫ pinReg R.S Q' := by
        unfold pinReg readP
        rw [AC.Register.case_comp, AC.Register.comp_case]
        have he : (AC.reg C R.S ◁ e.hom) ≫ (λ_ (AC.reg C R.S ⊗ Q')).inv =
            (λ_ (AC.reg C R.S ⊗ R.Q)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (AC.reg C R.S ◁ e.hom)) := by
          simp only [id_tensorHom]; rw [leftUnitor_inv_naturality]
        rw [he, AC.Register.case_context]
        congr 1; funext x
        simp only [id_tensorHom, Category.assoc]
        have hw : writeP x R.Q ≫ (AC.reg C R.S ◁ e.hom) = e.hom ≫ writeP x Q' := by
          unfold writeP; rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
        rw [hw, leftUnitor_naturality_assoc]
      rw [hpin, MonoidalCategory.whiskerLeft_comp_assoc, (R.mapQ e).pin_step j]
    · rw [← Category.assoc, R.step_written j q s, HProg.eval_comp]
      have hw : ∀ s', writeP s' R.Q ≫ (AC.reg C R.S ◁ e.hom) = e.hom ≫ writeP s' Q' := fun s' => by
        unfold writeP; rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
      have hL : (writeQ q (J.qIn j) ⊗ₘ writeP s R.Q) ≫ (J.iface.In j ◁ (AC.reg C R.S ◁ e.hom)) =
          (J.qInObj j ◁ e.hom) ≫ (writeQ q (J.qIn j) ⊗ₘ writeP s Q') := by
        rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hw s,
          MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, ← tensorHom_def]
      rw [← Category.assoc, hL, Category.assoc, (R.mapQ e).step_written j q s]
      simp only [mapQ, HProg.eval_map, HProg.eval_bind, HProg.eval_pure, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      congr 1; funext r
      rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hw r.2,
        MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, ← tensorHom_def]

/-- **Converter `Y` on the left half of `R : HSystem .empty (I.sum K)`**, fused into one flat `HSystem`. -/
@[reducible] def besideL (Y : HSystem I J) (R : HSystem (QIface.empty (C := C)) (I.sum K)) :
    HSystem (QIface.empty (C := C)) (J.sum K) where
  S := Y.S × R.S
  canS := inferInstance
  Q := Y.Q ⊗ R.Q
  init :=
    .map (λ_ (𝟙_ C)).inv <|
      (Y.init.whiskerR (𝟙_ C)).bind fun sy =>
        (R.init.whiskerL Y.Q).bind fun sr =>
          .pure (sy, sr)
  handle
    | .inl j, q, (sy, sr) =>
        .map (α_ (J.qInObj j) Y.Q R.Q).inv <|
          ((Y.handle j q sy).interp (R.relabel ⟨Sum.inl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩) sr).bind
            fun r => .map (α_ (J.qOutObj j) Y.Q R.Q).hom (.pure (r.1.1, (r.1.2, r.2)))
    | .inr k, q, (sy, sr) =>
        .map ((α_ (K.qInObj k) Y.Q R.Q).inv ≫ ((β_ (K.qInObj k) Y.Q).hom ▷ R.Q) ≫
            (α_ Y.Q (K.qInObj k) R.Q).hom) <|
          ((R.handle (.inr k) q sr).whiskerL Y.Q).bind fun r =>
            .map ((α_ Y.Q (K.qOutObj k) R.Q).inv ≫ ((β_ (K.qOutObj k) Y.Q).inv ▷ R.Q) ≫
                (α_ (K.qOutObj k) Y.Q R.Q).hom) <|
              .pure (r.1, (sy, r.2))

/-- **The fused `besideL Y R` simulates `AC.attach (Y.conv.parL K.iface) (R.res.restrict (QIface.sumRelabel I K))`**. -/
def besideLHom (Y : HSystem I J) (R : HSystem (QIface.empty (C := C)) (I.sum K)) :
    Resource.Hom ((besideL Y R).res.restrict (QIface.sumRelabel J K))
      (AC.attach (Y.conv.parL K.iface) (R.res.restrict (QIface.sumRelabel I K))) where
  h := unpackState Y.S Y.Q R.S R.Q
  init := by
    dsimp only [Resource.restrict, res, besideL, initM, AC.attach, Converter.parL, conv]
    rw [init_pair_unpack Y.init R.init, tensorHom_def']
  step p := by
    let mL : QRelabel (I.sum K) I := ⟨Sum.inl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    rcases p with j | k
    · rw [restrict_sumRelabel_inl]
      have hrun : (AC.attach (Y.conv.parL K.iface) (R.res.restrict (QIface.sumRelabel I K))).step (.inl j) =
          (AC.attach Y.conv (R.relabel mL).res).step j := by
        let eRes : Resource.Iso (R.res.restrict (QIface.sumRelabel I K)).restrictL (R.relabel mL).res :=
          { e := Iso.refl _
            init := by simp [Resource.restrictL, Resource.restrict, res, relabel, initM]
            step := fun i => by
              have h1 := (R.relabelIso mL).step i
              dsimp only [relabelIso, Resource.restrictL, Resource.restrict, res] at h1 ⊢
              simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id] at h1 ⊢
              rw [h1]
              change eqToHom rfl ▷ _ ≫ R.stepM (.inl i) ≫ eqToHom rfl ▷ _ =
                eqToHom rfl ▷ _ ≫ R.stepM (.inl i) ≫ eqToHom rfl ▷ _
              rfl }
        have hrun' : AC.run (R.res.restrict (QIface.sumRelabel I K)) (Y.answer j).embedL =
            AC.run (R.relabel mL).res (Y.answer j) := by
          rw [AC.run_embedL, AC.run_iso' eRes]
          simp [eRes]
        dsimp only [AC.attach, Converter.parL]
        exact congrArg (fun m => (α_ _ _ _).inv ≫ m ≫ (α_ _ _ _).hom) hrun'
      rw [hrun]
      show (besideL Y R).stepM (.inl j) ≫ (J.iface.Out j ◁ unpackState Y.S Y.Q R.S R.Q) =
        (J.iface.In j ◁ unpackState Y.S Y.Q R.S R.Q) ≫ (AC.attach Y.conv (R.relabel mL).res).step j
      refine step_written_ext (C := C) (S := Y.S × R.S) (J.qIn j) (Y.Q ⊗ R.Q) _ _ _ ?_ ?_ ?_ ?_ fun q ⟨sy, sr⟩ => ?_
      · exact (reassoc_of% ((besideL Y R).pin_in_step (.inl j))) _
      · rw [← whisker_exchange_assoc]
        exact congrArg (J.iface.In j ◁ unpackState Y.S Y.Q R.S R.Q ≫ ·) (attach_pin_in Y (R.relabel mL).res j)
      · exact (reassoc_of% ((besideL Y R).pin_step (.inl j))) _
      · rw [← MonoidalCategory.whiskerLeft_comp_assoc, unpackState, pinReg_readP]
      · rw [reassoc_of% ((besideL Y R).step_written (.inl j) q (sy, sr)), HProg.eval_comp]
        simp only [besideL, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
        have hrhs : (writeQ q (J.qIn j) ⊗ₘ writeP (sy, sr) (Y.Q ⊗ R.Q)) ≫
            (J.iface.In j ◁ unpackState Y.S Y.Q R.S R.Q) ≫ (AC.attach Y.conv (R.relabel mL).res).step j =
            (α_ (J.qInObj j) Y.Q R.Q).inv ≫
              ((Y.handle j q sy).interp (R.relabel mL) sr).eval fun r =>
                (α_ (J.qOutObj j) Y.Q R.Q).hom ≫ (writeQ r.1.1 (J.qOut j) ⊗ₘ (writeP r.1.2 Y.Q ⊗ₘ writeP r.2 R.Q)) := by
          rw [unpackState, writeQ_tensor_readP_assoc]
          exact attach_step_written Y (R.relabel mL) j q sy sr
        rw [hrhs]
        congr 2; funext r
        simp only [unpackState, writeQ_tensor_readP]
    · rw [restrict_sumRelabel_inr]
      have hpass : (AC.attach (Y.conv.parL K.iface) (R.res.restrict (QIface.sumRelabel I K))).step (.inr k) =
          (α_ (K.iface.In k) (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).inv ≫
          ((β_ (K.iface.In k) (AC.reg C Y.S ⊗ Y.Q)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
          (α_ (AC.reg C Y.S ⊗ Y.Q) (K.iface.In k) (AC.reg C R.S ⊗ R.Q)).hom ≫
          ((AC.reg C Y.S ⊗ Y.Q) ◁ R.stepM (.inr k)) ≫
          (α_ (AC.reg C Y.S ⊗ Y.Q) (K.iface.Out k) (AC.reg C R.S ⊗ R.Q)).inv ≫
          ((β_ (K.iface.Out k) (AC.reg C Y.S ⊗ Y.Q)).inv ▷ (AC.reg C R.S ⊗ R.Q)) ≫
          (α_ (K.iface.Out k) (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).hom := by
        dsimp only [AC.attach, Converter.parL]
        rw [AC.run_pass, restrict_sumRelabel_inr]
        simp only [Category.assoc]; rfl
      rw [hpass]
      show (besideL Y R).stepM (.inr k) ≫ (K.iface.Out k ◁ unpackState Y.S Y.Q R.S R.Q) =
        (K.iface.In k ◁ unpackState Y.S Y.Q R.S R.Q) ≫ _
      refine step_written_ext (C := C) (S := Y.S × R.S) (K.qIn k) (Y.Q ⊗ R.Q) _ _ _ ?_ ?_ ?_ ?_ fun q ⟨sy, sr⟩ => ?_
      · exact (reassoc_of% ((besideL Y R).pin_in_step (.inr k))) _
      · rw [← whisker_exchange_assoc]
        have hbraid : (pinQ (C := C) (K.Q k) (K.qIn k) ▷ ((AC.reg C Y.S ⊗ Y.Q) ⊗ (AC.reg C R.S ⊗ R.Q))) ≫
            (α_ _ (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).inv ≫
            ((β_ (K.iface.In k) (AC.reg C Y.S ⊗ Y.Q)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
            (α_ (AC.reg C Y.S ⊗ Y.Q) (K.iface.In k) (AC.reg C R.S ⊗ R.Q)).hom ≫
            ((AC.reg C Y.S ⊗ Y.Q) ◁ R.stepM (.inr k)) =
            (α_ _ (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).inv ≫
            ((β_ (K.iface.In k) (AC.reg C Y.S ⊗ Y.Q)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
            (α_ (AC.reg C Y.S ⊗ Y.Q) (K.iface.In k) (AC.reg C R.S ⊗ R.Q)).hom ≫
            ((AC.reg C Y.S ⊗ Y.Q) ◁ R.stepM (.inr k)) := by
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
            BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
            associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, R.pin_in_step (.inr k)]
        rw [reassoc_of% hbraid]
      · exact (reassoc_of% ((besideL Y R).pin_step (.inr k))) _
      · rw [← MonoidalCategory.whiskerLeft_comp_assoc, unpackState, pinReg_readP]
      · rw [reassoc_of% ((besideL Y R).step_written (.inr k) q (sy, sr)), HProg.eval_comp]
        simp only [besideL, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
        rw [unpackState, writeQ_tensor_readP_assoc,
          reassoc_of% (braid_write_hom (writeQ q (K.qIn k)) (writeP sy Y.Q) (writeP sr R.Q)),
          ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          R.step_written (.inr k) q sr, ← HProg.eval_whiskerL]
        simp only [HProg.eval_comp, Category.assoc]
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (HProg.eval _) (funext fun r => ?_))))
        simp only [writeQ_tensor_readP]
        exact braid_write_inv (writeQ r.1 (K.qOut k)) (writeP sy Y.Q) (writeP r.2 R.Q)

/-- **Converter `Y` on the right half of `R : HSystem .empty (K.sum I)`**, fused into one flat `HSystem`. -/
@[reducible] def besideR (Y : HSystem I J) (R : HSystem (QIface.empty (C := C)) (K.sum I)) :
    HSystem (QIface.empty (C := C)) (K.sum J) where
  S := Y.S × R.S
  canS := inferInstance
  Q := Y.Q ⊗ R.Q
  init :=
    .map (λ_ (𝟙_ C)).inv <|
      (Y.init.whiskerR (𝟙_ C)).bind fun sy =>
        (R.init.whiskerL Y.Q).bind fun sr =>
          .pure (sy, sr)
  handle
    | .inl k, q, (sy, sr) =>
        .map ((α_ (K.qInObj k) Y.Q R.Q).inv ≫ ((β_ (K.qInObj k) Y.Q).hom ▷ R.Q) ≫
            (α_ Y.Q (K.qInObj k) R.Q).hom) <|
          ((R.handle (.inl k) q sr).whiskerL Y.Q).bind fun r =>
            .map ((α_ Y.Q (K.qOutObj k) R.Q).inv ≫ ((β_ (K.qOutObj k) Y.Q).inv ▷ R.Q) ≫
                (α_ (K.qOutObj k) Y.Q R.Q).hom) <|
              .pure (r.1, (sy, r.2))
    | .inr j, q, (sy, sr) =>
        .map (α_ (J.qInObj j) Y.Q R.Q).inv <|
          ((Y.handle j q sy).interp (R.relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩) sr).bind
            fun r => .map (α_ (J.qOutObj j) Y.Q R.Q).hom (.pure (r.1.1, (r.1.2, r.2)))

/-- **The fused `besideR Y R` simulates `AC.attach (Converter.parR K.iface Y.conv) (R.res.restrict (QIface.sumRelabel K I))`**. -/
def besideRHom (Y : HSystem I J) (R : HSystem (QIface.empty (C := C)) (K.sum I)) :
    Resource.Hom ((besideR Y R).res.restrict (QIface.sumRelabel K J))
      (AC.attach (Converter.parR K.iface Y.conv) (R.res.restrict (QIface.sumRelabel K I))) where
  h := unpackState Y.S Y.Q R.S R.Q
  init := by
    dsimp only [Resource.restrict, res, besideR, initM, AC.attach, Converter.parR, conv]
    rw [init_pair_unpack Y.init R.init, tensorHom_def']
  step p := by
    let mR : QRelabel (K.sum I) I := ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    rcases p with k | j
    · rw [restrict_sumRelabel_inl]
      have hpass : (AC.attach (Converter.parR K.iface Y.conv) (R.res.restrict (QIface.sumRelabel K I))).step (.inl k) =
          (α_ (K.iface.In k) (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).inv ≫
          ((β_ (K.iface.In k) (AC.reg C Y.S ⊗ Y.Q)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
          (α_ (AC.reg C Y.S ⊗ Y.Q) (K.iface.In k) (AC.reg C R.S ⊗ R.Q)).hom ≫
          ((AC.reg C Y.S ⊗ Y.Q) ◁ R.stepM (.inl k)) ≫
          (α_ (AC.reg C Y.S ⊗ Y.Q) (K.iface.Out k) (AC.reg C R.S ⊗ R.Q)).inv ≫
          ((β_ (K.iface.Out k) (AC.reg C Y.S ⊗ Y.Q)).inv ▷ (AC.reg C R.S ⊗ R.Q)) ≫
          (α_ (K.iface.Out k) (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).hom := by
        dsimp only [AC.attach, Converter.parR]
        rw [AC.run_pass, restrict_sumRelabel_inl]
        simp only [Category.assoc]; rfl
      rw [hpass]
      show (besideR Y R).stepM (.inl k) ≫ (K.iface.Out k ◁ unpackState Y.S Y.Q R.S R.Q) =
        (K.iface.In k ◁ unpackState Y.S Y.Q R.S R.Q) ≫ _
      refine step_written_ext (C := C) (S := Y.S × R.S) (K.qIn k) (Y.Q ⊗ R.Q) _ _ _ ?_ ?_ ?_ ?_ fun q ⟨sy, sr⟩ => ?_
      · exact (reassoc_of% ((besideR Y R).pin_in_step (.inl k))) _
      · rw [← whisker_exchange_assoc]
        have hbraid : (pinQ (C := C) (K.Q k) (K.qIn k) ▷ ((AC.reg C Y.S ⊗ Y.Q) ⊗ (AC.reg C R.S ⊗ R.Q))) ≫
            (α_ _ (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).inv ≫
            ((β_ (K.iface.In k) (AC.reg C Y.S ⊗ Y.Q)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
            (α_ (AC.reg C Y.S ⊗ Y.Q) (K.iface.In k) (AC.reg C R.S ⊗ R.Q)).hom ≫
            ((AC.reg C Y.S ⊗ Y.Q) ◁ R.stepM (.inl k)) =
            (α_ _ (AC.reg C Y.S ⊗ Y.Q) (AC.reg C R.S ⊗ R.Q)).inv ≫
            ((β_ (K.iface.In k) (AC.reg C Y.S ⊗ Y.Q)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
            (α_ (AC.reg C Y.S ⊗ Y.Q) (K.iface.In k) (AC.reg C R.S ⊗ R.Q)).hom ≫
            ((AC.reg C Y.S ⊗ Y.Q) ◁ R.stepM (.inl k)) := by
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
            BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
            associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, R.pin_in_step (.inl k)]
        rw [reassoc_of% hbraid]
      · exact (reassoc_of% ((besideR Y R).pin_step (.inl k))) _
      · rw [← MonoidalCategory.whiskerLeft_comp_assoc, unpackState, pinReg_readP]
      · rw [reassoc_of% ((besideR Y R).step_written (.inl k) q (sy, sr)), HProg.eval_comp]
        simp only [besideR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
        rw [unpackState, writeQ_tensor_readP_assoc,
          reassoc_of% (braid_write_hom (writeQ q (K.qIn k)) (writeP sy Y.Q) (writeP sr R.Q)),
          ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          R.step_written (.inl k) q sr, ← HProg.eval_whiskerL]
        simp only [HProg.eval_comp, Category.assoc]
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (HProg.eval _) (funext fun r => ?_))))
        simp only [writeQ_tensor_readP]
        exact braid_write_inv (writeQ r.1 (K.qOut k)) (writeP sy Y.Q) (writeP r.2 R.Q)
    · rw [restrict_sumRelabel_inr]
      have hrun : (AC.attach (Converter.parR K.iface Y.conv) (R.res.restrict (QIface.sumRelabel K I))).step (.inr j) =
          (AC.attach Y.conv (R.relabel mR).res).step j := by
        let eRes : Resource.Iso (R.res.restrict (QIface.sumRelabel K I)).restrictR (R.relabel mR).res :=
          { e := Iso.refl _
            init := by simp [Resource.restrictR, Resource.restrict, res, relabel, initM]
            step := fun i => by
              have h1 := (R.relabelIso mR).step i
              dsimp only [relabelIso, Resource.restrictR, Resource.restrict, res] at h1 ⊢
              simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id] at h1 ⊢
              rw [h1]
              change eqToHom rfl ▷ _ ≫ R.stepM (.inr i) ≫ eqToHom rfl ▷ _ =
                eqToHom rfl ▷ _ ≫ R.stepM (.inr i) ≫ eqToHom rfl ▷ _
              rfl }
        have hrun' : AC.run (R.res.restrict (QIface.sumRelabel K I)) (Y.answer j).embedR =
            AC.run (R.relabel mR).res (Y.answer j) := by
          rw [AC.run_embedR, AC.run_iso' eRes]
          simp [eRes]
        dsimp only [AC.attach, Converter.parR]
        exact congrArg (fun m => (α_ _ _ _).inv ≫ m ≫ (α_ _ _ _).hom) hrun'
      rw [hrun]
      show (besideR Y R).stepM (.inr j) ≫ (J.iface.Out j ◁ unpackState Y.S Y.Q R.S R.Q) =
        (J.iface.In j ◁ unpackState Y.S Y.Q R.S R.Q) ≫ (AC.attach Y.conv (R.relabel mR).res).step j
      refine step_written_ext (C := C) (S := Y.S × R.S) (J.qIn j) (Y.Q ⊗ R.Q) _ _ _ ?_ ?_ ?_ ?_ fun q ⟨sy, sr⟩ => ?_
      · exact (reassoc_of% ((besideR Y R).pin_in_step (.inr j))) _
      · rw [← whisker_exchange_assoc]
        exact congrArg (J.iface.In j ◁ unpackState Y.S Y.Q R.S R.Q ≫ ·) (attach_pin_in Y (R.relabel mR).res j)
      · exact (reassoc_of% ((besideR Y R).pin_step (.inr j))) _
      · rw [← MonoidalCategory.whiskerLeft_comp_assoc, unpackState, pinReg_readP]
      · rw [reassoc_of% ((besideR Y R).step_written (.inr j) q (sy, sr)), HProg.eval_comp]
        simp only [besideR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
        have hrhs : (writeQ q (J.qIn j) ⊗ₘ writeP (sy, sr) (Y.Q ⊗ R.Q)) ≫
            (J.iface.In j ◁ unpackState Y.S Y.Q R.S R.Q) ≫ (AC.attach Y.conv (R.relabel mR).res).step j =
            (α_ (J.qInObj j) Y.Q R.Q).inv ≫
              ((Y.handle j q sy).interp (R.relabel mR) sr).eval fun r =>
                (α_ (J.qOutObj j) Y.Q R.Q).hom ≫ (writeQ r.1.1 (J.qOut j) ⊗ₘ (writeP r.1.2 Y.Q ⊗ₘ writeP r.2 R.Q)) := by
          rw [unpackState, writeQ_tensor_readP_assoc]
          exact attach_step_written Y (R.relabel mR) j q sy sr
        rw [hrhs]
        congr 2; funext r
        simp only [unpackState, writeQ_tensor_readP]

/-- Lift any classical resource (`CIface.Handler CIface.empty O Ts`) into a flat `HSystem` on `QIface.ofCIface O`. -/
@[reducible] def ofClassical {O : CIface C} {Ts : List (RegTy C)}
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler (CIface.empty (C := C)) O Ts) :
    HSystem (QIface.empty (C := C)) (QIface.ofCIface O) where
  S := Vals Ts
  canS := canHoldVals Ts
  Q := 𝟙_ C
  init := HProg.ofEffEmpty init
  handle j q s :=
    .map (λ_ (𝟙_ C)).hom <|
      (HProg.ofEffEmpty (h j q s)).bind fun r =>
        .map (λ_ (𝟙_ C)).inv (.pure r)

/-- **The lifted classical `HSystem` simulates the classical resource `h.res init`**! -/
def ofClassicalHom {O : CIface C} {Ts : List (RegTy C)}
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler (CIface.empty (C := C)) O Ts) :
    Resource.Hom (ofClassical init h).res (h.res init) where
  h := readP (𝟙_ C) (ctx (regs Ts)) (fun s => writeVals Ts s)
  init := by
    dsimp only [res, ofClassical, initM, CIface.Handler.res]
    rw [HProg.eval_comp]
    simp only [writeP_readP, HProg.eval_ofEffEmpty]
  step j := by
    dsimp only [res]
    refine step_written_ext (C := C) (q := none) (𝟙_ C) _ _ _ ?_ ?_ ?_ ?_ fun q s => ?_
    · rw [← Category.assoc, (ofClassical init h).pin_in_step j]
    · rw [← whisker_exchange_assoc]
      refine congrArg (packQ (O.Q j) none ◁ readP (𝟙_ C) (ctx (regs Ts)) (fun s => writeVals Ts s) ≫ ·) ?_
      simp only [CIface.Handler.answer, readVals, AC.Prog.close]
      unfold pinQ pinReg readP packQIso
      simp only [Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, Category.assoc]
      rw [AC.Register.case_whiskerRight, AC.Register.case_comp, AC.Register.comp_case]
      have hpre : (ρ_ (AC.reg C (O.Q j))).inv ▷ ctx (regs Ts) ≫
          (λ_ (AC.reg C (O.Q j) ⊗ 𝟙_ C)).inv ▷ ctx (regs Ts) ≫
          (α_ (𝟙_ C) (AC.reg C (O.Q j) ⊗ 𝟙_ C) (ctx (regs Ts))).hom ≫
          𝟙_ C ◁ (α_ (AC.reg C (O.Q j)) (𝟙_ C) (ctx (regs Ts))).hom =
          (λ_ (AC.reg C (O.Q j) ⊗ ctx (regs Ts))).inv ≫
          (𝟙 (𝟙_ C) ⊗ₘ (AC.reg C (O.Q j) ◁ (λ_ (ctx (regs Ts))).inv)) := by
        simp only [id_tensorHom]; monoidal
      rw [hpre, AC.Register.case_context]
      refine congrArg (AC.Register.case (λ_ (AC.reg C (O.Q j) ⊗ ctx (regs Ts))).inv) (funext fun q' => ?_)
      simp only [id_tensorHom, Category.assoc]
      rw [← Category.assoc _ ((ρ_ _).hom ▷ _), AC.Register.comp_case]
      have e : (𝟙_ C ◁ (λ_ (ctx (regs Ts))).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) (ctx (regs Ts))).inv ≫
          (((λ_ (𝟙_ C)).hom ≫ writeP q' (𝟙_ C)) ▷ ctx (regs Ts)) ≫
          ((ρ_ (AC.reg C (O.Q j))).hom ▷ ctx (regs Ts)) ≫
          (λ_ (AC.reg C (O.Q j) ⊗ ctx (regs Ts))).inv =
          (𝟙_ C ◁ ((λ_ (ctx (regs Ts))).inv ≫ (AC.Register.point q' ▷ ctx (regs Ts)))) := by
        unfold writeP; monoidal
      rw [AC.Register.comp_case, AC.Register.comp_case]
      dsimp only [qObj, ctx, regs]
      simp only [Category.assoc] at e ⊢
      rw [e, AC.Register.case_point]
    · rw [← Category.assoc, (ofClassical init h).pin_step j]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, pinReg_readP]
    · rw [← Category.assoc, (ofClassical init h).step_written j q s, HProg.eval_comp]
      rw [writeQ_tensor_readP_assoc]
      simp only [ofClassical, HProg.eval_map, HProg.eval_bind, HProg.eval_pure,
        writeQ_none, HProg.eval_ofEffEmpty, CIface.Handler.answer]
      have hw : AC.Register.point q ⊗ₘ writeVals Ts s =
          (λ_ (𝟙_ C)).hom ≫ writeVals (RegTy.of (O.Q j) :: Ts) (q, s) := by
        simp [writeVals]
      rw [hw, Category.assoc]
      have hbeta : writeVals (RegTy.of (O.Q j) :: Ts) (q, s) ≫
          (readVals (RegTy.of (O.Q j) :: Ts) fun x =>
            (h j x.1 x.2).toProg (Γ := []) fun y => .ret (writeVals (RegTy.of (O.A j) :: Ts) (y.1, y.2))).close =
          ((h j q s).toProg (Γ := []) fun y => .ret (writeVals (RegTy.of (O.A j) :: Ts) (y.1, y.2))).close := by
        let triv : AC.Resource (CIface.empty (C := C)).iface := ⟨𝟙_ C, 𝟙 _, fun i => i.elim⟩
        have hrun := writeVals_run_readVals (C := C) (P := (CIface.empty (C := C)).iface) triv
          (RegTy.of (O.Q j) :: Ts) (q, s)
          (fun x => (h j x.1 x.2).toProg (Γ := []) fun y => .ret (writeVals (RegTy.of (O.A j) :: Ts) (y.1, y.2)))
        have hclose : ∀ {A B : C} (p : AC.Prog (CIface.empty (C := C)).iface A B),
            p.close = (ρ_ A).inv ≫ AC.run triv p ≫ (ρ_ B).hom := by
          intro A B p
          induction p with
          | ret f => simp [AC.Prog.close, AC.run, triv]
          | call i => exact i.elim
          | case X L R f k ih =>
            simp only [AC.Prog.close, AC.run, triv, AC.Register.comp_case, AC.Register.case_comp, Category.assoc]
            have hf : (ρ_ _).inv ≫ (f ▷ 𝟙_ C) ≫ (α_ L (AC.reg C X ⊗ R) (𝟙_ C)).hom ≫
                (L ◁ (α_ (AC.reg C X) R (𝟙_ C)).hom) =
                f ≫ (𝟙 L ⊗ₘ (AC.reg C X ◁ (ρ_ R).inv)) := by
              simp only [id_tensorHom]
              rw [← rightUnitor_inv_naturality_assoc]; congr 1; monoidal
            rw [hf, AC.Register.case_context]
            congr 1; funext x
            simp only [id_tensorHom, ih x]
            have hr : (L ◁ (ρ_ R).inv) ≫ (α_ L R (𝟙_ C)).inv = (ρ_ (L ⊗ R)).inv := by monoidal
            rw [← Category.assoc (L ◁ (ρ_ R).inv), hr]
        rw [hclose, hclose, rightUnitor_inv_naturality_assoc, reassoc_of% hrun]
      rw [hbeta]
      congr 1
      have hret : ∀ y : O.A j × Vals Ts,
          (λ_ (𝟙_ C)).inv ≫ (AC.Register.point y.1 ⊗ₘ writeP y.2 (𝟙_ C)) ≫
            (packQ (O.A j) none ◁ readP (𝟙_ C) (ctx (regs Ts)) fun s => writeVals Ts s) =
          writeVals (RegTy.of (O.A j) :: Ts) (y.1, y.2) := fun y => by
        rw [← writeQ_none y.1, writeQ_tensor_readP, writeQ_none]; rfl
      simp_rw [hret]

/-! ## Port-wise simulation (`homOn_of_ports`, `hom_of_ports`) -/

/-- **Simulation up to a classical normaliser `N : R₁.S → R₁.S`**, proved port by port on plain Lean values!
`h : R₁.S → (R₁.Q ⟶ reg R₂.S ⊗ R₂.Q)` may read `R₁.S`, measure/transform `R₁.Q`, and write `R₂.S`. -/
def homOn_of_ports (R₁ R₂ : HSystem (QIface.empty (C := C)) J)
    (N : R₁.S → R₁.S)
    (h : R₁.S → (R₁.Q ⟶ AC.reg C R₂.S ⊗ R₂.Q))
    (hinitN : R₁.init.eval (fun s => writeP (N s) R₁.Q) = R₁.initM)
    (hstepN : ∀ j q s, (R₁.handle j q (N s)).eval (fun r => writeQ r.1 (J.qOut j) ⊗ₘ writeP (N r.2) R₁.Q) =
      (R₁.handle j q (N s)).eval (fun r => writeQ r.1 (J.qOut j) ⊗ₘ writeP r.2 R₁.Q))
    (hinit : R₁.init.eval h = R₂.initM)
    (hstep : ∀ j q s, (R₁.handle j q (N s)).eval (fun r => writeQ r.1 (J.qOut j) ⊗ₘ h r.2) =
      (writeQ q (J.qIn j) ⊗ₘ h (N s)) ≫ R₂.stepM j) :
    Resource.HomOn R₁.res R₂.res where
  I := readP R₁.Q (AC.reg C R₁.S ⊗ R₁.Q) (fun s => writeP (N s) R₁.Q)
  h := readP R₁.Q (AC.reg C R₂.S ⊗ R₂.Q) h
  init_I := by
    simp only [res, initM, HProg.eval_comp, writeP_readP]
    exact hinitN
  step_I j := by
    dsimp only [res]
    refine step_written_ext (C := C) (J.qIn j) R₁.Q _ _ _ ?_ ?_ ?_ ?_ fun q s => ?_
    · rw [← whisker_exchange_assoc, reassoc_of% (R₁.pin_in_step j)]
    · rw [← whisker_exchange_assoc, R₁.pin_in_step j]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, pinReg_readP]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, pinReg_readP]
    · rw [writeQ_tensor_readP_assoc, reassoc_of% (R₁.step_written j q (N s)), HProg.eval_comp]
      simp only [writeQ_tensor_readP]
      rw [writeQ_tensor_readP_assoc, R₁.step_written j q (N s)]
      exact hstepN j q s
  init := by
    simp only [res, initM, HProg.eval_comp, writeP_readP]
    exact hinit
  step j := by
    dsimp only [res]
    refine step_written_ext (C := C) (J.qIn j) R₁.Q _ _ _ ?_ ?_ ?_ ?_ fun q s => ?_
    · rw [← whisker_exchange_assoc, reassoc_of% (R₁.pin_in_step j)]
    · rw [← whisker_exchange_assoc, R₂.pin_in_step j]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, pinReg_readP]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, readP_comp, pinReg_readP]
    · rw [writeQ_tensor_readP_assoc, reassoc_of% (R₁.step_written j q (N s)), HProg.eval_comp]
      simp only [writeQ_tensor_readP]
      rw [readP_comp, writeQ_tensor_readP_assoc, writeP_readP]
      exact hstep j q s

/-- **Exact simulation `Resource.Hom R₁.res R₂.res`**, proved port by port on plain Lean values! -/
def hom_of_ports (R₁ R₂ : HSystem (QIface.empty (C := C)) J)
    (h : R₁.S → (R₁.Q ⟶ AC.reg C R₂.S ⊗ R₂.Q))
    (hinit : R₁.init.eval h = R₂.initM)
    (hstep : ∀ j q s, (R₁.handle j q s).eval (fun r => writeQ r.1 (J.qOut j) ⊗ₘ h r.2) =
      (writeQ q (J.qIn j) ⊗ₘ h s) ≫ R₂.stepM j) :
    Resource.Hom R₁.res R₂.res where
  h := readP R₁.Q (AC.reg C R₂.S ⊗ R₂.Q) h
  init := by
    simp only [res, initM, HProg.eval_comp, writeP_readP]
    exact hinit
  step j := by
    dsimp only [res]
    refine step_written_ext (C := C) (J.qIn j) R₁.Q _ _ _ ?_ ?_ ?_ ?_ fun q s => ?_
    · rw [← Category.assoc, R₁.pin_in_step j]
    · rw [← whisker_exchange_assoc, R₂.pin_in_step j]
    · rw [← Category.assoc, R₁.pin_step j]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, pinReg_readP]
    · rw [← Category.assoc, R₁.step_written j q s, HProg.eval_comp]
      simp only [writeQ_tensor_readP]
      rw [writeQ_tensor_readP_assoc]
      exact hstep j q s

/-- Attaching a relabelled converter `sys.convOn mI mJ` to `R` is isomorphic to attaching `sys.conv`
to `R.restrict mI` and restricting the outside by `mJ`. -/
def convOn_attachIso {I₀ J₀ : Interface C} (sys : HSystem I J)
    (mI : Relabel I₀ I.iface) (mJ : Relabel J.iface J₀) (R : Resource I₀) :
    Resource.Iso (AC.attach (sys.convOn mI mJ) R) ((AC.attach sys.conv (R.restrict mI)).restrict mJ) where
  e := Iso.refl _
  init := by simp [AC.attach, convOn, conv, Resource.restrict]
  step j := by
    simp only [AC.attach, convOn, conv, Resource.restrict, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id, AC.run_comp, AC.run_precomp, AC.run_rename, AC.run, Category.assoc]
    rw [associator_inv_naturality_left_assoc, associator_naturality_left]

end HSystem

end ACLang
