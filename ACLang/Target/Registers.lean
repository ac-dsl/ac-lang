/-
# A state's classical registers, read and written as one tuple

A handler looks at its classical registers, computes in Lean, and writes them back. A list of register
types `Ts` has values `Vals Ts`, a tuple. `readAll` looks at all of them, between the parts `Γ₀` and
`Γ` of the context, and continues with a Lean function of the tuple; `writeAll` prepares them holding
a tuple.
-/
import ACLang.Target.Classical

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- A classical register's type: a type the model can hold. Its register is the model's own. -/
structure RegTy (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
    [Classical C] where
  /-- The values. -/
  X : Type
  /-- The model can hold them. -/
  [can : CanHold C X]

attribute [instance] RegTy.can

/-- `X`, as a register type. -/
abbrev RegTy.of (X : Type) [CanHold C X] : RegTy C := ⟨X⟩

/-- The registers of a list of register types. -/
@[reducible] def regs : List (RegTy C) → List C
  | [] => []
  | T :: Ts => reg C T.X :: regs Ts

/-- The values of a list of register types: a tuple, closed off by `PUnit`. -/
@[reducible] def Vals : List (RegTy C) → Type
  | [] => PUnit
  | T :: Ts => T.X × Vals Ts

variable {P : Interface C}

/-- **Look at every register** of `Ts`, which sit after `Γ₀` and before `Γ`, and continue with a Lean
function of their values. -/
def readAll (Γ₀ Γ : List C) {B : C} :
    (Ts : List (RegTy C)) → (Vals Ts → Prog P (ctx (Γ₀ ++ᶜ Γ)) B) →
      Prog P (ctx (Γ₀ ++ᶜ (regs Ts ++ᶜ Γ))) B
  | [], k => k ⟨⟩
  | T :: Ts, k => caseAt T.X Γ₀ (regs Ts ++ᶜ Γ) fun x => readAll Γ₀ Γ Ts fun vs => k (x, vs)

/-- **Prepare every register** of `Ts`, holding `v`, after `Γ₀` and before `Γ`. -/
def writeAll (Γ₀ Γ : List C) :
    (Ts : List (RegTy C)) → Vals Ts → (ctx (Γ₀ ++ᶜ Γ) ⟶ ctx (Γ₀ ++ᶜ (regs Ts ++ᶜ Γ)))
  | [], _ => 𝟙 _
  | _ :: Ts, (x, vs) => writeAll Γ₀ Γ Ts vs ≫ intro Γ₀ (regs Ts ++ᶜ Γ) (Register.point x)

@[simp] theorem readAll_nil (Γ₀ Γ : List C) {B : C}
    (k : Vals ([] : List (RegTy C)) → Prog P (ctx (Γ₀ ++ᶜ Γ)) B) :
    readAll Γ₀ Γ [] k = k ⟨⟩ := rfl

@[simp] theorem readAll_cons (Γ₀ Γ : List C) {B : C} (T : RegTy C) (Ts : List (RegTy C))
    (k : Vals (T :: Ts) → Prog P (ctx (Γ₀ ++ᶜ Γ)) B) :
    readAll Γ₀ Γ (T :: Ts) k =
      caseAt T.X Γ₀ (regs Ts ++ᶜ Γ) fun x => readAll Γ₀ Γ Ts fun vs => k (x, vs) := rfl

@[simp] theorem writeAll_nil (Γ₀ Γ : List C) (v : Vals ([] : List (RegTy C))) :
    writeAll Γ₀ Γ [] v = 𝟙 _ := rfl

@[simp] theorem writeAll_cons (Γ₀ Γ : List C) (T : RegTy C) (Ts : List (RegTy C)) (x : T.X)
    (vs : Vals Ts) :
    writeAll Γ₀ Γ (T :: Ts) (x, vs) =
      writeAll Γ₀ Γ Ts vs ≫ intro Γ₀ (regs Ts ++ᶜ Γ) (Register.point x) := rfl

end ACLang
