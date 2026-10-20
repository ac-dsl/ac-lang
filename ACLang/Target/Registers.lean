/-
# A state's classical registers, read and written as one tuple

A handler looks at its classical registers, computes in Lean, and writes them back. Reasoning about
that register by register, in the category, costs as much as the state is large; this file lets the
reasoning stay in Lean, as the computation does.

A list of register types `Ts` has values `Vals Ts`, a tuple. `readAll` looks at all of them and
continues with a Lean function of the tuple; `writeAll` prepares them holding a tuple. Writing then
reading gives the tuple back (`writeAll_eval_readAll`): the register β-law, once for the whole list.

A **classically controlled map** `cc F Φ` reads the registers, writes `F v`, and does `Φ v` to the
rest of the context. Composing two composes the Lean functions (`cc_comp`), and two are equal when
their functions are (`cc_congr`): an equation between such maps is an equation between Lean
functions. Everything holds in every model; only `Register`'s laws are used.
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
    (Ts : List (RegTy C)) → (Vals Ts → Prog P (ctx (Γ₀ ++ Γ)) B) →
      Prog P (ctx (Γ₀ ++ (regs Ts ++ Γ))) B
  | [], k => k ⟨⟩
  | T :: Ts, k => caseAt T.X Γ₀ (regs Ts ++ Γ) fun x => readAll Γ₀ Γ Ts fun vs => k (x, vs)

/-- **Prepare every register** of `Ts`, holding `v`, after `Γ₀` and before `Γ`. -/
def writeAll (Γ₀ Γ : List C) :
    (Ts : List (RegTy C)) → Vals Ts → (ctx (Γ₀ ++ Γ) ⟶ ctx (Γ₀ ++ (regs Ts ++ Γ)))
  | [], _ => 𝟙 _
  | _ :: Ts, (x, vs) => writeAll Γ₀ Γ Ts vs ≫ intro Γ₀ (regs Ts ++ Γ) (Register.point x)

@[simp] theorem readAll_nil (Γ₀ Γ : List C) {B : C}
    (k : Vals ([] : List (RegTy C)) → Prog P (ctx (Γ₀ ++ Γ)) B) :
    readAll Γ₀ Γ [] k = k ⟨⟩ := rfl

@[simp] theorem readAll_cons (Γ₀ Γ : List C) {B : C} (T : RegTy C) (Ts : List (RegTy C))
    (k : Vals (T :: Ts) → Prog P (ctx (Γ₀ ++ Γ)) B) :
    readAll Γ₀ Γ (T :: Ts) k =
      caseAt T.X Γ₀ (regs Ts ++ Γ) fun x => readAll Γ₀ Γ Ts fun vs => k (x, vs) := rfl

@[simp] theorem writeAll_nil (Γ₀ Γ : List C) (v : Vals ([] : List (RegTy C))) :
    writeAll Γ₀ Γ [] v = 𝟙 _ := rfl

@[simp] theorem writeAll_cons (Γ₀ Γ : List C) (T : RegTy C) (Ts : List (RegTy C)) (x : T.X)
    (vs : Vals Ts) :
    writeAll Γ₀ Γ (T :: Ts) (x, vs) =
      writeAll Γ₀ Γ Ts vs ≫ intro Γ₀ (regs Ts ++ Γ) (Register.point x) := rfl

/-- **Writing, then reading, gives the values back.** -/
theorem writeAll_eval_readAll (Γ₀ Γ : List C) {B : C} :
    (Ts : List (RegTy C)) → (v : Vals Ts) →
      (k : Vals Ts → Prog (Interface.empty (C := C)) (ctx (Γ₀ ++ Γ)) B) →
      writeAll Γ₀ Γ Ts v ≫ (readAll Γ₀ Γ Ts k).eval = (k v).eval
  | [], ⟨⟩, k => by simp
  | T :: Ts, (x, vs), k => by
    rw [writeAll_cons, Category.assoc, readAll, intro_eval_caseAt,
      writeAll_eval_readAll Γ₀ Γ Ts vs]

/-- What follows reading every register can be done in every branch. -/
theorem eval_readAll_comp (Γ₀ Γ : List C) {B D : C} (h : B ⟶ D) :
    (Ts : List (RegTy C)) → (k : Vals Ts → (ctx (Γ₀ ++ Γ) ⟶ B)) →
      (readAll (P := Interface.empty (C := C)) Γ₀ Γ Ts fun v => .ret (k v)).eval ≫ h =
        (readAll Γ₀ Γ Ts fun v => .ret (k v ≫ h)).eval
  | [], k => by simp
  | T :: Ts, k => by
    simp only [readAll, eval_caseAt, Register.case_comp, Category.assoc]
    congr 1
    funext x
    rw [eval_readAll_comp Γ₀ Γ h Ts (fun vs => k (x, vs))]

/-- Reading every register, with equal branches: the same program. -/
theorem readAll_congr (Γ₀ Γ : List C) {B : C} (Ts : List (RegTy C))
    {k k' : Vals Ts → Prog P (ctx (Γ₀ ++ Γ)) B} (h : ∀ v, k v = k' v) :
    readAll Γ₀ Γ Ts k = readAll Γ₀ Γ Ts k' := by
  rw [funext h]

/-! ## Classically controlled maps -/

/-- **A classically controlled map**: look at the registers of `Ts` (between `Γ₀` and `Γ`), and for
their values `v`, do `Φ v` to the rest of the context and write the registers of `Ts'` holding
`F v`. -/
def cc (Γ₀ Γ Γ₀' Γ' : List C) (Ts Ts' : List (RegTy C)) (F : Vals Ts → Vals Ts')
    (Φ : Vals Ts → (ctx (Γ₀ ++ Γ) ⟶ ctx (Γ₀' ++ Γ'))) :
    ctx (Γ₀ ++ (regs Ts ++ Γ)) ⟶ ctx (Γ₀' ++ (regs Ts' ++ Γ')) :=
  (readAll (P := Interface.empty (C := C)) Γ₀ Γ Ts fun v =>
    .ret (Φ v ≫ writeAll Γ₀' Γ' Ts' (F v))).eval

/-- **Composing classically controlled maps composes their functions.** -/
theorem cc_comp (Γ₀ Γ Γ₀' Γ' Γ₀'' Γ'' : List C) (Ts Ts' Ts'' : List (RegTy C))
    (F : Vals Ts → Vals Ts') (Φ : Vals Ts → (ctx (Γ₀ ++ Γ) ⟶ ctx (Γ₀' ++ Γ')))
    (G : Vals Ts' → Vals Ts'') (Ψ : Vals Ts' → (ctx (Γ₀' ++ Γ') ⟶ ctx (Γ₀'' ++ Γ''))) :
    cc Γ₀ Γ Γ₀' Γ' Ts Ts' F Φ ≫ cc Γ₀' Γ' Γ₀'' Γ'' Ts' Ts'' G Ψ =
      cc Γ₀ Γ Γ₀'' Γ'' Ts Ts'' (fun v => G (F v)) (fun v => Φ v ≫ Ψ (F v)) := by
  unfold cc
  rw [eval_readAll_comp]
  congr 1
  apply readAll_congr
  intro v
  rw [Category.assoc, writeAll_eval_readAll, Prog.eval_ret, Category.assoc]

/-- **Two classically controlled maps are equal when their functions are.** -/
theorem cc_congr (Γ₀ Γ Γ₀' Γ' : List C) (Ts Ts' : List (RegTy C))
    {F G : Vals Ts → Vals Ts'} {Φ Ψ : Vals Ts → (ctx (Γ₀ ++ Γ) ⟶ ctx (Γ₀' ++ Γ'))}
    (hF : ∀ v, F v = G v) (hΦ : ∀ v, Φ v = Ψ v) :
    cc Γ₀ Γ Γ₀' Γ' Ts Ts' F Φ = cc Γ₀ Γ Γ₀' Γ' Ts Ts' G Ψ := by
  rw [funext hF, funext hΦ]

end ACLang
