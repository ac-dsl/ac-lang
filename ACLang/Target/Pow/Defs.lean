/-
# Powers

`n` copies side by side, for any `n`, a Lean number: of an interface (`Interface.pow`), of a converter
(`Converter.pow`), of a system (`Converter.powS`, copies paired as the core pairs systems). A
construction holds `n` times side by side (`ConstructsAgainst.pow`), by `ConstructsAgainst.par` and
induction; its errors (`powErrA`, `powErrS`) are the copies' own, each at the distinguisher with the
other copies' worlds at that point of the hybrid absorbed.
-/
import AC.Security.Compose


universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]

/-- `n` copies of an interface, side by side. -/
def Interface.pow (P : Interface C) : ℕ → Interface C
  | 0 => Interface.empty
  | n + 1 => P ⊕ᵢ P.pow n

variable {P Q S HX EX HY EY Z : Interface C}

/-- `n` copies of a converter, side by side. -/
def Converter.pow (π : Converter P Q) : (n : ℕ) → Converter (P.pow n) (Q.pow n)
  | 0 => Converter.id _
  | n + 1 => π.par (π.pow n)

/-- `n` copies of a system, paired. -/
def Converter.powS (X : Converter Interface.empty (HX ⊕ᵢ EX)) :
    (n : ℕ) → Converter Interface.empty (HX.pow n ⊕ᵢ EX.pow n)
  | 0 => Converter.relay (Relabel.leftUnitorInv Interface.empty)
  | n + 1 => X.pair (X.powS n)

section construct

variable {X : Converter Interface.empty (HX ⊕ᵢ EX)} {Y : Converter Interface.empty (HY ⊕ᵢ EY)}
  (π : Converter HX HY) (βX : Converter EX Z) (βY : Converter EY Z) (σ : Converter EY EX)

variable (X Y) in
/-- The availability error of `n` copies. -/
def powErrA (εa : Err (HY ⊕ᵢ Z)) : (n : ℕ) → Err (HY.pow n ⊕ᵢ Z.pow n)
  | 0 => fun _ => 0
  | n + 1 => fun D =>
    εa ((((X.powS n).comp ((π.pow n).parL (EX.pow n))).comp
      (Converter.parR (HY.pow n) (βX.pow n))).absorbR HY Z |>.comp D) +
    powErrA εa n (((Y.comp (Converter.parR HY βY)).absorbL (HY.pow n) (Z.pow n)).comp D)

variable (X Y) in
/-- The security error of `n` copies. -/
def powErrS (εs : Err (HY ⊕ᵢ EX)) : (n : ℕ) → Err (HY.pow n ⊕ᵢ EX.pow n)
  | 0 => fun _ => 0
  | n + 1 => fun D =>
    εs (((X.powS n).comp ((π.pow n).parL (EX.pow n))).absorbR HY EX |>.comp D) +
    powErrS εs n (((Y.comp (Converter.parR HY σ)).absorbL (HY.pow n) (EX.pow n)).comp D)

end construct

end AC
