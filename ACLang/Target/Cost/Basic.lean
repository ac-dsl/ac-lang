/-
# Strengths compose

How a composite's bound is read off its error, term by term: a sum's bound is the sum of the bounds,
an error at a distinguisher with `α` absorbed is bounded at the budget `α` turns `b` into, and `n`
copies sum the copy's bound along the hybrid steps (`powBound`). `#strength` assembles these.
-/
import ACLang.Target.Cost.Defs
import ACLang.Target.Pow.Defs

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {M : CostModel C} {P Q : Interface C}

theorem strength_zero : Strength M (fun _ : Distinguisher P => (0 : ℝ)) fun _ => 0 :=
  fun _ _ _ => le_rfl

theorem strength_const (c : ℝ) : Strength M (fun _ : Distinguisher P => c) fun _ => c :=
  fun _ _ _ => le_rfl

theorem strength_add {ε₁ ε₂ : Err P} {f₁ f₂ : M.Budget → ℝ} (h₁ : Strength M ε₁ f₁)
    (h₂ : Strength M ε₂ f₂) : Strength M (fun D => ε₁ D + ε₂ D) fun b => f₁ b + f₂ b :=
  fun b D hD => add_le_add (h₁ b D hD) (h₂ b D hD)

/-- **An error at a distinguisher with `α` absorbed** is bounded at `α`'s overhead. -/
theorem strength_absorb {ε : Err P} {f : M.Budget → ℝ} (h : Strength M ε f) {α : Converter P Q}
    {t : M.Budget → M.Budget} (hα : Overhead M α t) :
    Strength M (fun D => ε (α.comp D)) fun b => f (t b) :=
  fun b D hD => h _ _ (hα D b hD)

theorem strength_mono {ε : Err P} {f g : M.Budget → ℝ} (h : Strength M ε f) (hfg : ∀ b, f b ≤ g b) :
    Strength M ε g :=
  fun b D hD => (h b D hD).trans (hfg b)

/-- In the trivial model, every converter costs nothing. -/
theorem overhead_trivial (α : Converter P Q) : Overhead CostModel.trivial α fun b => b :=
  fun _ _ _ => True.intro

section pow

variable {HX EX HY EY : Interface C} {X : Converter Interface.empty (HX ⊕ᵢ EX)}
  {Y : Converter Interface.empty (HY ⊕ᵢ EY)} {π : Converter HX HY} {σ : Converter EY EX}

/-- **`n` copies**: the copy's bound along the hybrid steps, at the overheads of absorbing the other
copies — `X`'s on the left, `Y`'s on the right. -/
theorem strength_powErrS {εs : Err (HY ⊕ᵢ EX)} {f : M.Budget → ℝ} (h : Strength M εs f)
    {t₁ t₂ : ℕ → M.Budget → M.Budget}
    (h₁ : ∀ n, Overhead M (((X.powS n).comp ((π.pow n).parL (EX.pow n))).absorbR HY EX) (t₁ n))
    (h₂ : ∀ n, Overhead M ((Y.comp (Converter.parR HY σ)).absorbL (HY.pow n) (EX.pow n)) (t₂ n)) :
    ∀ n, Strength M (powErrS X Y π σ εs n) (powBound f t₁ t₂ n)
  | 0 => strength_zero
  | n + 1 => strength_add (strength_absorb h (h₁ n)) (strength_absorb (strength_powErrS h h₁ h₂ n) (h₂ n))

end pow

end ACLang
