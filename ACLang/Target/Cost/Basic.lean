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
import ACLang.Target.Compose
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

/-! ### Composing claims that hold only within budgets

The core's `seq` and `par` ask that the classes of the steps contain the first step's distinguishers
with the converters absorbed (`ca`, `cs`). For classes `M.cls b` this is `Overhead`, and a step at
the budget `b` of the composite is needed at the larger budgets the overheads give — availability at
`ta b`, security at `ts b`: the two fields of a `ConstructsAgainst` are taken at their own budgets. -/

section within

variable {HR ER HT ET HU EU Z : Interface C} {R : Converter Interface.empty (HR ⊕ᵢ ER)}
  {π : Converter HR HT} {σ : Converter ET ER} {βR : Converter ER Z}
  {T : Converter Interface.empty (HT ⊕ᵢ ET)}
  {U : Converter Interface.empty (HU ⊕ᵢ EU)} {ρ : Converter HT HU} {τ : Converter EU ET}
  {βT : Converter ET Z} {βU : Converter EU Z}
  {ε₁a : M.Budget → Err (HT ⊕ᵢ Z)} {ε₁s : M.Budget → Err (HT ⊕ᵢ ER)}
  {ε₂a : M.Budget → Err (HU ⊕ᵢ Z)} {ε₂s : M.Budget → Err (HU ⊕ᵢ ET)}

/-- **Sequential composition, within budgets.** If `π` builds `T` and `ρ` builds `U` against the
distinguishers within every budget, `π ; ρ` builds `U` within `b`, the first step's errors taken at the
budgets `ta b`, `ts b` that absorbing `ρ` costs, the second's security at `ts' b` (absorbing the
simulator). -/
theorem constructsAgainst_seq_within {ta ts ts' : M.Budget → M.Budget}
    (hρa : Overhead M (ρ.parL Z) ta) (hρs : Overhead M (ρ.parL ER) ts)
    (hσ : Overhead M (Converter.parR HU σ) ts')
    (h₁ : ∀ b, ConstructsAgainst (M.cls b) (M.cls b) R π T βR βT σ (ε₁a b) (ε₁s b))
    (h₂ : ∀ b, ConstructsAgainst (M.cls b) (M.cls b) T ρ U βT βU τ (ε₂a b) (ε₂s b)) (b : M.Budget) :
    ConstructsAgainst (M.cls b) (M.cls b) R (π.comp ρ) U βR βU (τ.comp σ)
      (fun D => ε₁a (ta b) ((ρ.parL Z).comp D) + ε₂a b D)
      (fun D => ε₁s (ts b) ((ρ.parL ER).comp D) + ε₂s (ts' b) ((Converter.parR HU σ).comp D)) :=
  ConstructsAgainst.seq (𝒟₁a := M.cls (ta b)) (𝒟₁s := M.cls (ts b)) (𝒟₂a := M.cls b)
    (𝒟₂s := M.cls (ts' b))
    ⟨(h₁ (ta b)).availability, (h₁ (ts b)).security⟩
    ⟨(h₂ b).availability, (h₂ (ts' b)).security⟩
    (fun D hD => ⟨hρa D b hD, hD⟩) (fun D hD => ⟨hρs D b hD, hσ D b hD⟩)

/-- **Side by side, within budgets**: each component's errors at the budgets that absorbing the other
component's world costs (the four overheads the core's `par` asks the classes to be closed under). -/
theorem constructsAgainst_par_within {HX EX HY EY HX' EX' HY' EY' Z Z' : Interface C}
    {X : Converter Interface.empty (HX ⊕ᵢ EX)} {Y : Converter Interface.empty (HY ⊕ᵢ EY)}
    {X' : Converter Interface.empty (HX' ⊕ᵢ EX')} {Y' : Converter Interface.empty (HY' ⊕ᵢ EY')}
    {π : Converter HX HY} {π' : Converter HX' HY'} {βX : Converter EX Z} {βY : Converter EY Z}
    {βX' : Converter EX' Z'} {βY' : Converter EY' Z'} {σ : Converter EY EX} {σ' : Converter EY' EX'}
    {ε₁a : M.Budget → Err (HY ⊕ᵢ Z)} {ε₁s : M.Budget → Err (HY ⊕ᵢ EX)}
    {ε₂a : M.Budget → Err (HY' ⊕ᵢ Z')} {ε₂s : M.Budget → Err (HY' ⊕ᵢ EX')}
    {ta₁ ta₂ ts₁ ts₂ : M.Budget → M.Budget}
    (hA₁ : Overhead M (((X'.comp (π'.parL EX')).comp (Converter.parR HY' βX')).absorbR HY Z) ta₁)
    (hA₂ : Overhead M ((Y.comp (Converter.parR HY βY)).absorbL HY' Z') ta₂)
    (hS₁ : Overhead M ((X'.comp (π'.parL EX')).absorbR HY EX) ts₁)
    (hS₂ : Overhead M ((Y.comp (Converter.parR HY σ)).absorbL HY' EX') ts₂)
    (h₁ : ∀ b, ConstructsAgainst (M.cls b) (M.cls b) X π Y βX βY σ (ε₁a b) (ε₁s b))
    (h₂ : ∀ b, ConstructsAgainst (M.cls b) (M.cls b) X' π' Y' βX' βY' σ' (ε₂a b) (ε₂s b))
    (b : M.Budget) :
    ConstructsAgainst (M.cls b) (M.cls b) (X.pair X') (π.par π') (Y.pair Y') (βX.par βX')
      (βY.par βY') (σ.par σ')
      (fun D => ε₁a (ta₁ b) ((((X'.comp (π'.parL EX')).comp (Converter.parR HY' βX')).absorbR HY Z).comp D) +
        ε₂a (ta₂ b) (((Y.comp (Converter.parR HY βY)).absorbL HY' Z').comp D))
      (fun D => ε₁s (ts₁ b) (((X'.comp (π'.parL EX')).absorbR HY EX).comp D) +
        ε₂s (ts₂ b) (((Y.comp (Converter.parR HY σ)).absorbL HY' EX').comp D)) :=
  ConstructsAgainst.par (𝒟₁a := M.cls (ta₁ b)) (𝒟₁s := M.cls (ts₁ b)) (𝒟₂a := M.cls (ta₂ b))
    (𝒟₂s := M.cls (ts₂ b))
    ⟨(h₁ (ta₁ b)).availability, (h₁ (ts₁ b)).security⟩
    ⟨(h₂ (ta₂ b)).availability, (h₂ (ts₂ b)).security⟩
    (fun D hD => ⟨hA₁ D b hD, hA₂ D b hD⟩) (fun D hD => ⟨hS₁ D b hD, hS₂ D b hD⟩)

/-- **Retargeting, within budgets**: the benign outside changed along `ζ`; availability read at the
distinguisher with `ζ` absorbed, one budget up (`t`), as the overhead of `ζ` says. -/
theorem constructsAgainst_retarget_within {HF EF Z Z' : Interface C}
    {R : Converter Interface.empty (HR ⊕ᵢ ER)} {π : Converter HR HF}
    {F : Converter Interface.empty (HF ⊕ᵢ EF)} {βR : Converter ER Z} {βF : Converter EF Z}
    {σ : Converter EF ER} {εa : M.Budget → Err (HF ⊕ᵢ Z)} {εs : M.Budget → Err (HF ⊕ᵢ ER)}
    {t : M.Budget → M.Budget} (ζ : Converter Z Z') (hζ : Overhead M (Converter.parR HF ζ) t)
    (h : ∀ b, ConstructsAgainst (M.cls b) (M.cls b) R π F βR βF σ (εa b) (εs b)) (b : M.Budget) :
    ConstructsAgainst (M.cls b) (M.cls b) R π F (βR.comp ζ) (βF.comp ζ) σ
      (fun D => εa (t b) ((Converter.parR HF ζ).comp D)) (εs b) :=
  ACLang.ConstructsAgainst.retarget (𝒟a' := M.cls b) ⟨(h (t b)).availability, (h b).security⟩ ζ
    (fun D hD => hζ D b hD)

end within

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
