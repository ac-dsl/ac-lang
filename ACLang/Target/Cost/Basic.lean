/-
# Bounds compose, and become the core's statements

How a composite's error is bounded term by term: a sum's bound is the sum of the bounds, an error at
a distinguisher with `α` absorbed is bounded at the budget `α` turns `b` into, and `n` copies sum
the copy's bound along the hybrid steps (`powBound`). `#strength` assembles these.

The bounds then go back into the core's statements. An assumption's bound comes from one: `X` and
`Y` indistinguishable is `Y` secure as `X`'s ideal, with the identity protocol and simulator
(`secure_id_iff`). And a claim proved against every distinguisher, with its errors bounded within
`M`, holds against the class `M.cls b` within the bounds at `b`: `constructs_within`, and
`advConstructs_within` for an adaptive claim, by the core's `mono` and `restrict`.
-/
import ACLang.Target.Cost.Defs
import ACLang.Target.Pow.Defs
import AC.Security.Adaptive

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {M : CostModel C} {P Q : Interface C}

theorem errBound_zero : ErrBound M (fun _ : Distinguisher P => (0 : ℝ)) fun _ => 0 :=
  fun _ _ _ => le_rfl

theorem errBound_const (c : ℝ) : ErrBound M (fun _ : Distinguisher P => c) fun _ => c :=
  fun _ _ _ => le_rfl

theorem errBound_add {ε₁ ε₂ : Err P} {f₁ f₂ : M.Budget → ℝ} (h₁ : ErrBound M ε₁ f₁)
    (h₂ : ErrBound M ε₂ f₂) : ErrBound M (fun D => ε₁ D + ε₂ D) fun b => f₁ b + f₂ b :=
  fun b D hD => add_le_add (h₁ b D hD) (h₂ b D hD)

/-- **An error at a distinguisher with `α` absorbed** is bounded at `α`'s overhead. -/
theorem errBound_absorb {ε : Err P} {f : M.Budget → ℝ} (h : ErrBound M ε f) {α : Converter P Q}
    {t : M.Budget → M.Budget} (hα : Overhead M α t) :
    ErrBound M (fun D => ε (α.comp D)) fun b => f (t b) :=
  fun b D hD => h _ _ (hα D b hD)

theorem errBound_mono {ε : Err P} {f g : M.Budget → ℝ} (h : ErrBound M ε f) (hfg : ∀ b, f b ≤ g b) :
    ErrBound M ε g :=
  fun b D hD => (h b D hD).trans (hfg b)

/-- In the trivial model, every converter costs nothing. -/
theorem overhead_trivial (α : Converter P Q) : Overhead CostModel.trivial α fun b => b :=
  fun _ _ _ => True.intro

section pow

variable {HX EX HY EY : Interface C} {X : Converter Interface.empty (HX ⊕ᵢ EX)}
  {Y : Converter Interface.empty (HY ⊕ᵢ EY)} {π : Converter HX HY} {σ : Converter EY EX}

/-- **`n` copies**: the copy's bound along the hybrid steps, at the overheads of absorbing the other
copies — `X`'s on the left, `Y`'s on the right. -/
theorem errBound_powErrS {εs : Err (HY ⊕ᵢ EX)} {f : M.Budget → ℝ} (h : ErrBound M εs f)
    {t₁ t₂ : ℕ → M.Budget → M.Budget}
    (h₁ : ∀ n, Overhead M (((X.powS n).comp ((π.pow n).parL (EX.pow n))).absorbR HY EX) (t₁ n))
    (h₂ : ∀ n, Overhead M ((Y.comp (Converter.parR HY σ)).absorbL (HY.pow n) (EX.pow n)) (t₂ n)) :
    ∀ n, ErrBound M (powErrS X Y π σ εs n) (powBound f t₁ t₂ n)
  | 0 => errBound_zero
  | n + 1 => errBound_add (errBound_absorb h (h₁ n)) (errBound_absorb (errBound_powErrS h h₁ h₂ n) (h₂ n))

end pow

/-! ## Assumptions are the core's statements -/

section assumptions

variable {H E : Interface C} {X Y : Converter Interface.empty (H ⊕ᵢ E)}

/-- **Indistinguishable is secure**: `Y` is `X`'s ideal, with nothing to build and nothing to
simulate, exactly when every distinguisher of `𝒟` tells them apart within `ε`. -/
theorem secure_id_iff {𝒟 : Set (Distinguisher (H ⊕ᵢ E))} {ε : Err (H ⊕ᵢ E)} :
    Secure 𝒟 X (Converter.id H) Y (Converter.id E) ε ↔ ∀ D ∈ 𝒟, dist D X Y ≤ ε D := by
  refine forall₂_congr fun D _ => ?_
  rw [dist_comm, dist_q (V₁ := X) (V₂ := Y) (by simp) (by simp)]

/-- An assumption's bound, within the budgets of `M`. -/
theorem errBound_of_secure {f : M.Budget → ℝ}
    (h : ∀ b, Secure (M.cls b) X (Converter.id H) Y (Converter.id E) fun _ => f b) :
    ErrBound M (fun D => dist D X Y) f :=
  fun b => secure_id_iff.1 (h b)

/-- An assumption's bound against every distinguisher, in any cost model. -/
theorem errBound_of_secure_univ {c : ℝ}
    (h : Secure Set.univ X (Converter.id H) Y (Converter.id E) fun _ => c) :
    ErrBound M (fun D => dist D X Y) fun _ => c :=
  fun _ D _ => secure_id_iff.1 h D (Set.mem_univ D)

end assumptions

/-! ## Claims within a budget -/

section claims

variable {HR ER HF EF Z : Interface C} {R : Converter Interface.empty (HR ⊕ᵢ ER)}
  {π : Converter HR HF} {F : Converter Interface.empty (HF ⊕ᵢ EF)} {βR : Converter ER Z}
  {βF : Converter EF Z} {σ : Converter EF ER} {εa : Err (HF ⊕ᵢ Z)} {εs : Err (HF ⊕ᵢ ER)}
  {fa fs : M.Budget → ℝ}

/-- **A construction within a budget**: against the distinguishers within `b`, within its errors'
bounds at `b`. -/
theorem constructs_within (h : Constructs R π F βR βF σ εa εs) (ha : ErrBound M εa fa)
    (hs : ErrBound M εs fs) (b : M.Budget) :
    ConstructsAgainst (M.cls b) (M.cls b) R π F βR βF σ (fun _ => fa b) (fun _ => fs b) :=
  h.mono (Set.subset_univ _) (Set.subset_univ _) (ha b) (hs b)

/-- A construction against classes, within a budget: against those of its classes within `b`. -/
theorem constructsAgainst_within {𝒟a : Set (Distinguisher (HF ⊕ᵢ Z))}
    {𝒟s : Set (Distinguisher (HF ⊕ᵢ ER))} (h : ConstructsAgainst 𝒟a 𝒟s R π F βR βF σ εa εs)
    (ha : ErrBound M εa fa) (hs : ErrBound M εs fs) (b : M.Budget) :
    ConstructsAgainst (𝒟a ∩ M.cls b) (𝒟s ∩ M.cls b) R π F βR βF σ (fun _ => fa b) (fun _ => fs b) :=
  h.mono Set.inter_subset_left Set.inter_subset_left (fun D hD => ha b D hD.2)
    (fun D hD => hs b D hD.2)

end claims

section adaptive

variable {HF Z : Interface C} {ι : Type} {𝔄 : AdvModel ι HF} {ℓ : HF.Port → Option ι} {ER EF : Set ι → Interface C}
  {RW : ∀ X, Converter Interface.empty (HF ⊕ᵢ ER X)} {F : ∀ X, Converter Interface.empty (HF ⊕ᵢ EF X)}
  {βR : ∀ X, Converter (ER X) Z} {βF : ∀ X, Converter (EF X) Z} {σ : ∀ X, Converter (EF X) (ER X)}
  {εa : Set ι → Err (HF ⊕ᵢ Z)} {εs : ∀ X, Err (HF ⊕ᵢ ER X)} {fa fs : Set ι → M.Budget → ℝ}

/-- **An adaptive construction within a budget**: every guarantee, and availability, against the
distinguishers within `b`. -/
theorem advConstructs_within (h : AdvConstructs 𝔄 ℓ RW F βR βF σ εa εs)
    (ha : ∀ X, ErrBound M (εa X) (fa X)) (hs : ∀ X, ErrBound M (εs X) (fs X)) (b : M.Budget) :
    AdvConstructsAgainst (respecting ℓ (· = ∅) Z ∩ M.cls b) (𝔄.restrict fun _ => M.cls b) RW F βR βF σ
      (fun X _ => fa X b) (fun X _ => fs X b) :=
  AdvConstructs.restrict h (fun _ => M.cls b) (fun X => ha X b) (fun X => hs X b)

end adaptive

end ACLang
