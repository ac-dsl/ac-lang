/-
# Powers: the construction

Copies of a stack are stacks of copies (`Converter.pow_comp`), and a construction holds `n` times
side by side (`ConstructsAgainst.pow`), by `ConstructsAgainst.par` and induction.
-/
import ACLang.Target.Pow.Defs

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]

variable {P Q S HX EX HY EY Z : Interface C}

/-- Copies of a stack are stacks of copies. -/
theorem Converter.pow_comp (α : Converter P Q) (β : Converter Q S) :
    (n : ℕ) → (α.comp β).pow n ≈ (α.pow n).comp (β.pow n)
  | 0 => Converter.q_eq_q.1 (by rw [Converter.q_comp]; exact (Category.comp_id _).symm)
  | n + 1 => (Converter.Equiv.par (Converter.Equiv.refl _) (pow_comp α β n)).trans
      (Converter.interchange _ _ _ _)

section construct

variable {X : Converter Interface.empty (HX ⊕ᵢ EX)} {Y : Converter Interface.empty (HY ⊕ᵢ EY)}
  (π : Converter HX HY) (βX : Converter EX Z) (βY : Converter EY Z) (σ : Converter EY EX)

variable {π βX βY σ} in
/-- **A construction, `n` times side by side.** -/
theorem ConstructsAgainst.pow {εa : Err (HY ⊕ᵢ Z)} {εs : Err (HY ⊕ᵢ EX)}
    (h : Constructs X π Y βX βY σ εa εs) :
    (n : ℕ) → Constructs (X.powS n) (π.pow n) (Y.powS n) (βX.pow n) (βY.pow n) (σ.pow n)
      (powErrA X Y π βX βY εa n) (powErrS X Y π σ εs n)
  | 0 => ConstructsAgainst.refl _ _ _ _
  | n + 1 => h.par (pow h n)

end construct

end AC
