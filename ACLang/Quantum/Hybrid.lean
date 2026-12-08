/-
# Flat hybrid systems: one classical state type `S` beside one quantum state object `Q`

A hybrid resource or converter holds:
* a single classical state type `S : Type` (a plain Lean structure or product, held in one register `reg C S`);
* a single quantum state object `Q : C` (`𝟙_ C` when purely classical, `Qubits n` for one quantum register, etc.).

Its categorical state is ALWAYS `reg C S ⊗ Q` (tensor depth 2, whether `S` has 1 field or 40 fields).
No per-field `List (RegTy C)` tensor chains, no `Vals.split`/`Vals.append`, no `capp`/`eqToHom`, and no
separate `HRes`/`HConv`/`WRes`/`Footprint` split: resources (`I = QIface.empty`), converters (single- or
multi-face), and fused worlds are all `HSystem I J`.
-/
import AC.System.HomOn
import AC.System.Pair
import AC.System.Reshape
import ACLang.Target.Classical
import ACLang.Target.Eff.Defs

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory BraidedCategory AC

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-! ## Flat hybrid interfaces -/

/-- Quantum carrier of an optional quantum payload (`𝟙_ C` when purely classical). -/
@[reducible] def qObj {C : Type u} [Category.{v} C] [MonoidalCategory C] : Option C → C
  | none => 𝟙_ C
  | some Q => Q

/-- Interface wire for a classical value `X` and an optional quantum payload `q`:
for `none` (purely classical port), this is `AC.reg C X` — definitionally equal to `CIface.iface`.
For `some Q`, this is `AC.reg C X ⊗ Q`. -/
@[reducible] def packQ {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [Model C] [Classical C] (X : Type) [CanHold C X] : Option C → C
  | none => AC.reg C X
  | some Q => AC.reg C X ⊗ Q

/-- Canonical isomorphism `packQ X q ≅ AC.reg C X ⊗ qObj q`. -/
@[reducible] def packQIso {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [Model C] [Classical C] (X : Type) [CanHold C X] :
    (q : Option C) → packQ (C := C) X q ≅ AC.reg C X ⊗ qObj q
  | none => (ρ_ (AC.reg C X)).symm
  | some Q => Iso.refl (AC.reg C X ⊗ Q)

/-- A **hybrid interface**: at each port, one classical type and an optional quantum object for the
question and for the answer. -/
structure QIface where
  /-- The ports. -/
  Port : Type
  /-- The question's classical type (`Unit` when none). -/
  Q : Port → Type
  /-- The question's optional quantum object (`none` when purely classical). -/
  qIn : Port → Option C
  /-- The answer's classical type (`Unit` when none). -/
  A : Port → Type
  /-- The answer's optional quantum object (`none` when purely classical). -/
  qOut : Port → Option C
  /-- Every question's classical type can be held. -/
  canQ : ∀ j, CanHold C (Q j)
  /-- Every answer's classical type can be held. -/
  canA : ∀ j, CanHold C (A j)

attribute [instance] QIface.canQ QIface.canA

variable {C}

/-- Quantum carrier of a port's question (`𝟙_ C` when purely classical). -/
@[reducible] def QIface.qInObj (I : QIface C) (j : I.Port) : C := qObj (I.qIn j)

/-- Quantum carrier of a port's answer (`𝟙_ C` when purely classical). -/
@[reducible] def QIface.qOutObj (I : QIface C) (j : I.Port) : C := qObj (I.qOut j)

/-- The core interface a hybrid interface stands for: `packQ (Q j) (qIn j)` and `packQ (A j) (qOut j)`. -/
@[reducible] def QIface.iface (I : QIface C) : Interface C where
  Port := I.Port
  In j := packQ (C := C) (I.Q j) (I.qIn j)
  Out j := packQ (C := C) (I.A j) (I.qOut j)

/-- The empty hybrid interface. -/
@[reducible] def QIface.empty : QIface C where
  Port := PEmpty
  Q := PEmpty.elim
  qIn := PEmpty.elim
  A := PEmpty.elim
  qOut := PEmpty.elim
  canQ j := j.elim
  canA j := j.elim

/-- Two hybrid interfaces side by side. -/
@[reducible] def QIface.sum (I J : QIface C) : QIface C where
  Port := I.Port ⊕ J.Port
  Q | .inl i => I.Q i | .inr j => J.Q j
  qIn | .inl i => I.qIn i | .inr j => J.qIn j
  A | .inl i => I.A i | .inr j => J.A j
  qOut | .inl i => I.qOut i | .inr j => J.qOut j
  canQ | .inl i => I.canQ i | .inr j => J.canQ j
  canA | .inl i => I.canA i | .inr j => J.canA j

/-- A classical interface viewed as a hybrid interface with no quantum payloads.
Its `.iface` is definitionally equal to `I.iface`. -/
@[reducible] def QIface.ofCIface (I : CIface C) : QIface C where
  Port := I.Port
  Q := I.Q
  qIn _ := none
  A := I.A
  qOut _ := none
  canQ := I.canQ
  canA := I.canA

/-- The sum at the hybrid level is the sum in the core, port by port. -/
@[reducible] def QIface.sumRelabel (I J : QIface C) : Relabel (I.sum J).iface (I.iface ⊕ᵢ J.iface) where
  f := id
  hIn j := by cases j <;> rfl
  hOut j := by cases j <;> rfl

/-- The reverse sum relabelling. -/
@[reducible] def QIface.sumRelabel' (I J : QIface C) : Relabel (I.iface ⊕ᵢ J.iface) (I.sum J).iface where
  f := id
  hIn j := by cases j <;> rfl
  hOut j := by cases j <;> rfl

/-- The empty hybrid interface is the core's empty interface. -/
def QIface.emptyRelabel : Relabel (Interface.empty (C := C)) (QIface.empty (C := C)).iface where
  f := PEmpty.elim
  hIn j := j.elim
  hOut j := j.elim

/-- A resource on `I.sum J`, read on `I.iface ⊕ᵢ J.iface`. -/
@[reducible] def QIface.unsum {I J : QIface C} (R : Resource (I.sum J).iface) :
    Resource (I.iface ⊕ᵢ J.iface) where
  State := R.State
  init := R.init
  step
    | .inl i => R.step (.inl i)
    | .inr j => R.step (.inr j)

/-- A relabelling between hybrid interfaces, preserving classical types and quantum objects. -/
structure QRelabel (I J : QIface C) where
  f : J.Port → I.Port
  hQ : ∀ j, I.Q (f j) = J.Q j
  hqIn : ∀ j, I.qIn (f j) = J.qIn j
  hA : ∀ j, I.A (f j) = J.A j
  hqOut : ∀ j, I.qOut (f j) = J.qOut j

/-- A hybrid relabelling induces a core relabelling. -/
def QRelabel.toRelabel {I J : QIface C} (m : QRelabel I J) : Relabel I.iface J.iface where
  f := m.f
  hIn j := by
    have hq := m.hQ j
    have hqi := m.hqIn j
    have hpack : ∀ (X Y : Type) (hX : CanHold C X) (hY : CanHold C Y) (q₁ q₂ : Option C),
        X = Y → q₁ = q₂ →
        @packQ C _ _ _ _ _ X hX q₁ = @packQ C _ _ _ _ _ Y hY q₂ := by
      intro X Y hX hY q₁ q₂ eX eq; subst eX; subst eq; rfl
    exact hpack _ _ (J.canQ j) (I.canQ (m.f j)) _ _ hq.symm hqi.symm
  hOut j := by
    have ha := m.hA j
    have hqo := m.hqOut j
    have hpack : ∀ (X Y : Type) (hX : CanHold C X) (hY : CanHold C Y) (q₁ q₂ : Option C),
        X = Y → q₁ = q₂ →
        @packQ C _ _ _ _ _ X hX q₁ = @packQ C _ _ _ _ _ Y hY q₂ := by
      intro X Y hX hY q₁ q₂ eX eq; subst eX; subst eq; rfl
    exact hpack _ _ (J.canA j) (I.canA (m.f j)) _ _ ha.symm hqo.symm

/-! ## Depth-1 classical register combinators -/

section regOps

/-- Write a classical value `x : X` in front of quantum state `Q`. -/
def writeP {X : Type} [CanHold C X] (x : X) (Q : C) : Q ⟶ AC.reg C X ⊗ Q :=
  (λ_ Q).inv ≫ (AC.Register.point x ▷ Q)

/-- Read a classical register `X` in front of quantum state `Q`, continuing with `k x : Q ⟶ D`. -/
def readP {X : Type} [CanHold C X] (Q D : C) (k : X → (Q ⟶ D)) : AC.reg C X ⊗ Q ⟶ D :=
  AC.Register.case (L := 𝟙_ C) (R := Q) (λ_ (AC.reg C X ⊗ Q)).inv fun x => (λ_ Q).hom ≫ k x

/-- Pinch (measure and re-prepare) the classical register `X` in front of `Q`. -/
def pinReg (X : Type) [CanHold C X] (Q : C) : AC.reg C X ⊗ Q ⟶ AC.reg C X ⊗ Q :=
  readP Q (AC.reg C X ⊗ Q) (fun x => writeP x Q)

@[simp, reassoc]
theorem writeP_readP {X : Type} [CanHold C X] (x : X) (Q D : C) (k : X → (Q ⟶ D)) :
    writeP x Q ≫ readP Q D k = k x := by
  unfold writeP readP
  rw [AC.Register.comp_case]
  have e : (λ_ Q).inv ≫ (AC.Register.point x ▷ Q) ≫ (λ_ (AC.reg C X ⊗ Q)).inv =
      (λ_ Q).inv ≫ (𝟙_ C ◁ ((λ_ Q).inv ≫ (AC.Register.point x ▷ Q))) := by
    monoidal
  rw [Category.assoc, e, ← AC.Register.comp_case, AC.Register.case_point]
  monoidal

@[reassoc]
theorem readP_comp {X : Type} [CanHold C X] (Q D D' : C) (k : X → (Q ⟶ D)) (g : D ⟶ D') :
    readP Q D k ≫ g = readP Q D' (fun x => k x ≫ g) := by
  unfold readP
  rw [AC.Register.case_comp]
  congr 1; funext x; simp only [Category.assoc]

@[simp, reassoc]
theorem pinReg_readP {X : Type} [CanHold C X] (Q D : C) (k : X → (Q ⟶ D)) :
    pinReg X Q ≫ readP Q D k = readP Q D k := by
  rw [pinReg, readP_comp]
  congr 1; funext x; exact writeP_readP x Q D k

@[simp, reassoc]
theorem writeP_pinReg {X : Type} [CanHold C X] (x : X) (Q : C) :
    writeP x Q ≫ pinReg X Q = writeP x Q :=
  writeP_readP x Q _ _

theorem readP_ext_pin {X : Type} [CanHold C X] (Q D : C) (f g : AC.reg C X ⊗ Q ⟶ D)
    (hf : pinReg X Q ≫ f = f) (hg : pinReg X Q ≫ g = g)
    (h : ∀ x, writeP x Q ≫ f = writeP x Q ≫ g) : f = g := by
  rw [← hf, ← hg, pinReg, readP_comp, readP_comp]
  congr 1; funext x; exact h x

theorem whiskerLeft_pinReg_eq_case {X : Type} [CanHold C X] (L Q D : C) (m : L ⊗ (AC.reg C X ⊗ Q) ⟶ D) :
    (L ◁ pinReg X Q) ≫ m = AC.Register.case (L := L) (R := Q) (𝟙 _) (fun x => (L ◁ writeP x Q) ≫ m) := by
  unfold pinReg readP
  rw [AC.Register.whiskerLeft_case, AC.Register.case_comp]
  have e1 : (L ◁ (λ_ (AC.reg C X ⊗ Q)).inv) ≫ (α_ L (𝟙_ C) (AC.reg C X ⊗ Q)).inv =
      (ρ_ L).inv ▷ (AC.reg C X ⊗ Q) := by monoidal
  have e2 : ∀ x, ((α_ L (𝟙_ C) Q).hom ≫ (L ◁ ((λ_ Q).hom ≫ writeP x Q))) ≫ m =
      ((ρ_ L).hom ▷ Q) ≫ (L ◁ writeP x Q) ≫ m := by
    intro x
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    have : (α_ L (𝟙_ C) Q).hom ≫ (L ◁ (λ_ Q).hom) = (ρ_ L).hom ▷ Q := by monoidal
    rw [← Category.assoc ((α_ L (𝟙_ C) Q).hom), this]
  rw [e1]
  simp_rw [e2]
  have hL := AC.Register.case_iso_left (C := C) (X := X) (𝟙 (L ⊗ (AC.reg C X ⊗ Q))) (ρ_ L).symm
    (fun x => (L ◁ writeP x Q) ≫ m)
  simpa only [Iso.symm_hom, Iso.symm_inv, Category.id_comp] using hL.symm

theorem whiskerLeft_pinReg_case {X : Type} [CanHold C X] (L Q D : C) (k : X → (L ⊗ Q ⟶ D)) :
    (L ◁ pinReg X Q) ≫ AC.Register.case (L := L) (R := Q) (𝟙 _) k =
      AC.Register.case (L := L) (R := Q) (𝟙 _) k := by
  rw [whiskerLeft_pinReg_eq_case]
  congr 1; funext x
  rw [AC.Register.comp_case, Category.comp_id]
  exact AC.Register.case_point (C := C) x k

theorem whiskerLeft_pinReg_ext {X : Type} [CanHold C X] (L Q D : C) (f g : L ⊗ (AC.reg C X ⊗ Q) ⟶ D)
    (hf : (L ◁ pinReg X Q) ≫ f = f) (hg : (L ◁ pinReg X Q) ≫ g = g)
    (h : ∀ x, (L ◁ writeP x Q) ≫ f = (L ◁ writeP x Q) ≫ g) : f = g := by
  rw [← hf, ← hg, whiskerLeft_pinReg_eq_case, whiskerLeft_pinReg_eq_case]
  congr 1; funext x; exact h x

/-- `sample` followed by a morphism `h` pushes `h` into every branch. -/
theorem sample_comp_hom {X : Type} [Fintype X] [Nonempty X] [CanHold C X] {A D D' : C}
    (g : X → (A ⟶ D)) (h : D ⟶ D') :
    sample (C := C) X g ≫ h = sample (C := C) X (fun x => g x ≫ h) := by
  unfold sample sampleWith
  rw [AC.Register.case_comp]
  congr 1; funext x; simp only [Category.assoc]

/-- A bystander on the left of `sample` pushes inside every branch. -/
theorem whiskerLeft_sample_hom {X : Type} [Fintype X] [Nonempty X] [CanHold C X] (E : C) {A D : C}
    (g : X → (A ⟶ D)) :
    E ◁ sample (C := C) X g = sample (C := C) X (fun x => E ◁ g x) :=
  Uniform.whiskerLeft_sample E g

/-- A bystander on the right of `sample` pushes inside every branch. -/
theorem sample_whiskerRight_hom {X : Type} [Fintype X] [Nonempty X] [CanHold C X] {A D : C}
    (g : X → (A ⟶ D)) (R : C) :
    sample (C := C) X g ▷ R = sample (C := C) X (fun x => g x ▷ R) := by
  let _ : Uniform C X := CanHold.uniform X
  let u : 𝟙_ C ⟶ AC.reg C X := @Uniform.unif C _ _ _ _ X _ _ _ inferInstance
  have e : ∀ (f : A ⟶ D), f ▷ R = (β_ A R).hom ≫ (R ◁ f) ≫ (β_ R D).hom := by
    intro f
    rw [BraidedCategory.braiding_naturality_right, ← Category.assoc,
      SymmetricCategory.symmetry, Category.id_comp]
  rw [e, whiskerLeft_sample_hom, sample_comp_hom]
  unfold sample sampleWith
  rw [AC.Register.comp_case]
  change AC.Register.case ((β_ A R).hom ≫ (λ_ (R ⊗ A)).inv ≫ (u ▷ (R ⊗ A)) ≫ (λ_ (AC.reg C X ⊗ (R ⊗ A))).inv) _ =
    AC.Register.case ((λ_ (A ⊗ R)).inv ≫ (u ▷ (A ⊗ R)) ≫ (λ_ (AC.reg C X ⊗ (A ⊗ R))).inv) _
  have hb : (β_ A R).hom ≫ (λ_ (R ⊗ A)).inv ≫ (u ▷ (R ⊗ A)) ≫ (λ_ (AC.reg C X ⊗ (R ⊗ A))).inv =
      ((λ_ (A ⊗ R)).inv ≫ (u ▷ (A ⊗ R)) ≫ (λ_ (AC.reg C X ⊗ (A ⊗ R))).inv) ≫
        (𝟙 (𝟙_ C) ⊗ₘ (AC.reg C X ◁ (β_ A R).hom)) := by
    simp only [id_tensorHom, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_inv_naturality]
  rw [hb, AC.Register.case_context]
  congr 1; funext x
  simp only [id_tensorHom]
  rw [leftUnitor_naturality_assoc, ← e]

/-- Write classical value `x` beside the optional quantum carrier `qObj q` into `packQ X q`. -/
def writeQ {X : Type} [CanHold C X] (x : X) (q : Option C) : qObj q ⟶ packQ (C := C) X q :=
  writeP x (qObj q) ≫ (packQIso X q).inv

/-- Pinch (measure and re-prepare) the classical register of `packQ X q`. -/
def pinQ (X : Type) [CanHold C X] (q : Option C) : packQ (C := C) X q ⟶ packQ (C := C) X q :=
  (packQIso X q).hom ≫ pinReg X (qObj q) ≫ (packQIso X q).inv

@[simp, reassoc]
theorem writeQ_packQIso_hom {X : Type} [CanHold C X] (x : X) (q : Option C) :
    writeQ (C := C) x q ≫ (packQIso X q).hom = writeP x (qObj q) := by
  simp [writeQ]

@[simp, reassoc]
theorem writeQ_pinQ {X : Type} [CanHold C X] (x : X) (q : Option C) :
    writeQ (C := C) x q ≫ pinQ X q = writeQ x q := by
  simp [writeQ, pinQ, writeP_pinReg_assoc]

@[simp, reassoc]
theorem pinQ_idem (X : Type) [CanHold C X] (q : Option C) :
    pinQ (C := C) X q ≫ pinQ X q = pinQ X q := by
  simp only [pinQ, Category.assoc, Iso.inv_hom_id_assoc]
  have h : pinReg (C := C) X (qObj q) ≫ pinReg X (qObj q) = pinReg X (qObj q) :=
    pinReg_readP (C := C) (qObj q) _ _
  rw [reassoc_of% h]

@[simp]
theorem writeQ_none {X : Type} [CanHold C X] (x : X) :
    writeQ (C := C) x none = AC.Register.point x := by
  simp only [writeQ, qObj, packQIso, Iso.symm_inv, writeP, Category.assoc]
  rw [rightUnitor_naturality, ← MonoidalCategory.unitors_equal]
  simp

@[simp]
theorem writeQ_some {X : Type} [CanHold C X] (x : X) (Q : C) :
    writeQ (C := C) x (some Q) = writeP x Q := by
  simp [writeQ]

end regOps

/-! ## Flat hybrid programs (`HProg`) -/

/-- **A flat hybrid program**: transforms quantum state `Q₁` to `Q₂`, asks questions of `I`, and returns
a classical Lean value of type `α`. Zero list contexts, zero `eqToHom`. -/
inductive HProg (I : QIface C) : C → C → Type → Type (max u v 1)
  /-- Finish with a classical result `a`, quantum state untouched. -/
  | pure {Q : C} {α : Type} (a : α) : HProg I Q Q α
  /-- Apply a quantum channel `f : Q₁ ⟶ Q₂` and continue. -/
  | map {Q₁ Q₂ Q₃ : C} {α : Type} (f : Q₁ ⟶ Q₂) (k : HProg I Q₂ Q₃ α) : HProg I Q₁ Q₃ α
  /-- Apply a measurement `f : Q₁ ⟶ L ⊗ (reg X ⊗ R)` and branch on `x : X` with remaining quantum state `L ⊗ R`. -/
  | meas {Q₁ L R Q₃ : C} (X : Type) (hX : CanHold C X := by infer_instance) {α : Type}
      (f : Q₁ ⟶ L ⊗ (@AC.reg C _ _ X (@CanHold.register C _ _ _ _ _ X hX) ⊗ R))
      (k : X → HProg I (L ⊗ R) Q₃ α) : HProg I Q₁ Q₃ α
  /-- Draw `x : X` uniformly and continue. -/
  | draw {Q₁ Q₂ : C} (X : Type) (fX : Fintype X := by infer_instance) (nX : Nonempty X := by infer_instance)
      (hX : CanHold C X := by infer_instance) {α : Type}
      (k : X → HProg I Q₁ Q₂ α) : HProg I Q₁ Q₂ α
  /-- Ask port `j` of `I` with classical payload `q` and quantum payload split by `pre`, then branch on `I.A j`. -/
  | ask {Q₁ Q₂ Q₃ : C} {α : Type} (j : I.Port) (q : I.Q j)
      (pre : Q₁ ⟶ Q₂ ⊗ I.qInObj j)
      (k : I.A j → HProg I (Q₂ ⊗ I.qOutObj j) Q₃ α) : HProg I Q₁ Q₃ α

namespace HProg

variable {I J : QIface C}

/-- Sequential composition of hybrid programs. -/
def bind {Q₁ Q₂ Q₃ : C} {α β : Type} : HProg I Q₁ Q₂ α → (α → HProg I Q₂ Q₃ β) → HProg I Q₁ Q₃ β
  | .pure a, g => g a
  | .map f k, g => .map f (k.bind g)
  | .meas X hX f k, g => .meas X hX f fun x => (k x).bind g
  | .draw X fX nX hX k, g => .draw X fX nX hX fun x => (k x).bind g
  | .ask j q pre k, g => .ask j q pre fun a => (k a).bind g

/-- A classical loop over a list, threading classical state `σ` through a quantum-preserving body. -/
def forEach {Q : C} {γ σ : Type} : List γ → σ → (γ → σ → HProg I Q Q σ) → HProg I Q Q σ
  | [], s, _ => .pure s
  | x :: xs, s, f => (f x s).bind fun s' => forEach xs s' f

/-- Carry a quantum bystander `L` on the left of a hybrid program (associators only, zero braidings!). -/
def whiskerL (L : C) {Q₁ Q₂ : C} {α : Type} : HProg I Q₁ Q₂ α → HProg I (L ⊗ Q₁) (L ⊗ Q₂) α
  | .pure a => .pure a
  | .map f k => .map (L ◁ f) (k.whiskerL L)
  | .meas X hX f k => .meas X hX ((L ◁ f) ≫ (α_ L _ _).inv)
      fun x => .map (α_ L _ _).hom ((k x).whiskerL L)
  | .draw X fX nX hX k => .draw X fX nX hX fun x => (k x).whiskerL L
  | .ask j q pre k => .ask j q ((L ◁ pre) ≫ (α_ L _ _).inv)
      fun a => .map (α_ L _ _).hom ((k a).whiskerL L)

/-- Carry a quantum bystander `R` on the right of a hybrid program. -/
def whiskerR (R : C) {Q₁ Q₂ : C} {α : Type} : HProg I Q₁ Q₂ α → HProg I (Q₁ ⊗ R) (Q₂ ⊗ R) α
  | .pure a => .pure a
  | .map f k => .map (f ▷ R) (k.whiskerR R)
  | .meas X hX f k => .meas X hX ((f ▷ R) ≫ (α_ _ _ R).hom ≫ (_ ◁ (α_ _ _ R).hom))
      fun x => .map (α_ _ _ R).inv ((k x).whiskerR R)
  | .draw X fX nX hX k => .draw X fX nX hX fun x => (k x).whiskerR R
  | .ask j q pre k =>
      .ask j q ((pre ▷ R) ≫ (α_ _ _ R).hom ≫ (_ ◁ (β_ (I.qInObj j) R).hom) ≫ (α_ _ R _).inv)
        fun a => .map ((α_ _ R _).hom ≫ (_ ◁ (β_ R (I.qOutObj j)).hom) ≫ (α_ _ _ R).inv) ((k a).whiskerR R)

/-- Rename the ports a hybrid program asks along a `QRelabel`. -/
def rename (m : QRelabel I J) {Q₁ Q₂ : C} {α : Type} : HProg J Q₁ Q₂ α → HProg I Q₁ Q₂ α
  | .pure a => .pure a
  | .map f k => .map f (k.rename m)
  | .meas X hX f k => .meas X hX f fun x => (k x).rename m
  | .draw X fX nX hX k => .draw X fX nX hX fun x => (k x).rename m
  | .ask j q pre k =>
      .ask (m.f j) (m.hQ j ▸ q) (pre ≫ (_ ◁ eqToHom (congrArg qObj (m.hqIn j).symm)))
        fun a => .map (_ ◁ eqToHom (congrArg qObj (m.hqOut j))) ((k (m.hA j ▸ a)).rename m)

/-- Compile a flat hybrid program with an arbitrary `AC.Prog` continuation. -/
def toProgK {Q₁ Q₂ D : C} {α : Type} :
    HProg I Q₁ Q₂ α → (α → AC.Prog I.iface Q₂ D) → AC.Prog I.iface Q₁ D
  | .pure a, k => k a
  | .map f m, k => (m.toProgK k).precomp f
  | .meas X hX f m, k =>
      letI := hX
      AC.Prog.case X _ _ f fun x => (m x).toProgK k
  | .draw X fX nX hX m, k =>
      letI := fX; letI := nX; letI := hX; letI : Uniform C X := CanHold.uniform X
      AC.Prog.case X (𝟙_ C) _ ((λ_ _).inv ≫ (@Uniform.unif C _ _ _ _ X _ _ _ inferInstance ▷ _) ≫ (λ_ _).inv)
        fun x => ((m x).toProgK k).precomp (λ_ _).hom
  | .ask j q pre m, k =>
      .call j _ (pre ≫ (_ ◁ writeQ q (I.qIn j)))
        (AC.Prog.case (I.A j) _ (I.qOutObj j) (_ ◁ (packQIso (I.A j) (I.qOut j)).hom) fun a => (m a).toProgK k)

/-- Compile a flat hybrid program into `ac-core`'s `AC.Prog I.iface`. -/
def toProg {Q₁ Q₂ D : C} {α : Type} (c : HProg I Q₁ Q₂ α) (g : α → (Q₂ ⟶ D)) :
    AC.Prog I.iface Q₁ D :=
  c.toProgK fun a => .ret (g a)

/-- Evaluate a closed hybrid program (asking nothing) directly to a morphism of `C`. -/
def eval {Q₁ Q₂ D : C} {α : Type} : HProg (QIface.empty (C := C)) Q₁ Q₂ α → (α → (Q₂ ⟶ D)) → (Q₁ ⟶ D)
  | .pure a, g => g a
  | .map f k, g => f ≫ k.eval g
  | .meas _ hX f k, g =>
      letI := hX
      AC.Register.case f fun x => (k x).eval g
  | .draw X fX nX hX k, g =>
      letI := fX; letI := nX; letI := hX
      sample X fun x => (k x).eval g
  | .ask j _ _ _, _ => j.elim

omit [SymmetricCategory C] [Model C] [Classical C] in
theorem rename_precomp' {P Q : Interface C} (m : Relabel P Q) {A' A B : C} (f : A' ⟶ A) (p : AC.Prog Q A B) :
    (p.precomp f).rename m = (p.rename m).precomp f := by
  cases p <;> simp [AC.Prog.precomp, AC.Prog.rename]

theorem eval_eq_toProg_eval {Q₁ Q₂ D : C} {α : Type} (c : HProg (QIface.empty (C := C)) Q₁ Q₂ α)
    (g : α → (Q₂ ⟶ D)) :
    ((c.toProg g).rename QIface.emptyRelabel).eval = c.eval g := by
  induction c with
  | pure a => rfl
  | map f k ih =>
    simp only [toProg, toProgK, eval, rename_precomp', eval_precomp]
    exact congrArg (f ≫ ·) (ih g)
  | meas X hX f k ih =>
    simp only [toProg, toProgK, eval, Prog.rename, Prog.eval]
    congr 1; funext x; exact ih x g
  | draw X fX nX hX k ih =>
    simp only [toProg, toProgK, eval, Prog.rename, Prog.eval, rename_precomp', eval_precomp,
      sample, sampleWith]
    congr 1; funext x; exact congrArg ((λ_ _).hom ≫ ·) (ih x g)
  | ask j => exact j.elim

theorem bind_assoc {Q₁ Q₂ Q₃ Q₄ : C} {α β γ : Type} (c : HProg I Q₁ Q₂ α)
    (f : α → HProg I Q₂ Q₃ β) (g : β → HProg I Q₃ Q₄ γ) :
    (c.bind f).bind g = c.bind fun a => (f a).bind g := by
  induction c with
  | pure a => rfl
  | map m k ih => simp only [bind, ih]
  | meas X hX m k ih => simp only [bind]; congr 1; funext x; exact ih x f
  | draw X fX nX hX k ih => simp only [bind]; congr 1; funext x; exact ih x f
  | ask j q pre k ih => simp only [bind]; congr 1; funext a; exact ih a f

theorem toProgK_bind {Q₁ Q₂ Q₃ D : C} {α β : Type} (c : HProg I Q₁ Q₂ α)
    (f : α → HProg I Q₂ Q₃ β) (k : β → AC.Prog I.iface Q₃ D) :
    (c.bind f).toProgK k = c.toProgK fun a => (f a).toProgK k := by
  induction c with
  | pure a => rfl
  | map m c ih => simp only [bind, toProgK, ih]
  | meas X hX m c ih => simp only [bind, toProgK]; congr 1; funext x; exact ih x f
  | draw X fX nX hX c ih => simp only [bind, toProgK]; congr 1; funext x; rw [ih x f]
  | ask j q pre c ih => simp only [bind, toProgK]; congr 2; funext a; exact ih a f

theorem toProg_bind {Q₁ Q₂ Q₃ D : C} {α β : Type} (c : HProg I Q₁ Q₂ α)
    (f : α → HProg I Q₂ Q₃ β) (g : β → (Q₃ ⟶ D)) :
    (c.bind f).toProg g = c.toProgK fun a => (f a).toProg g :=
  toProgK_bind c f _

@[simp] theorem eval_pure {Q D : C} {α : Type} (a : α) (g : α → (Q ⟶ D)) :
    eval (C := C) (.pure a) g = g a := rfl

@[simp] theorem eval_map {Q₁ Q₂ Q₃ D : C} {α : Type} (f : Q₁ ⟶ Q₂)
    (k : HProg (QIface.empty (C := C)) Q₂ Q₃ α) (g : α → (Q₃ ⟶ D)) :
    eval (.map f k) g = f ≫ eval k g := rfl

@[simp] theorem eval_meas {Q₁ L R Q₃ D : C} (X : Type) (hX : CanHold C X) {α : Type}
    (f : Q₁ ⟶ L ⊗ (@AC.reg C _ _ X (@CanHold.register C _ _ _ _ _ X hX) ⊗ R))
    (k : X → HProg (QIface.empty (C := C)) (L ⊗ R) Q₃ α) (g : α → (Q₃ ⟶ D)) :
    eval (.meas X hX f k) g = @AC.Register.case C _ _ X (@CanHold.register C _ _ _ _ _ X hX) _ _ _ _ f
      (fun x => eval (k x) g) := rfl

@[simp] theorem eval_draw {Q₁ Q₂ D : C} (X : Type) (fX : Fintype X) (nX : Nonempty X) (hX : CanHold C X) {α : Type}
    (k : X → HProg (QIface.empty (C := C)) Q₁ Q₂ α) (g : α → (Q₂ ⟶ D)) :
    eval (.draw X fX nX hX k) g = letI := fX; letI := nX; letI := hX; sample X (fun x => eval (k x) g) := rfl

theorem eval_bind {Q₁ Q₂ Q₃ D : C} {α β : Type} (c : HProg (QIface.empty (C := C)) Q₁ Q₂ α)
    (f : α → HProg (QIface.empty (C := C)) Q₂ Q₃ β) (g : β → (Q₃ ⟶ D)) :
    (c.bind f).eval g = c.eval fun a => (f a).eval g := by
  induction c with
  | pure a => rfl
  | map m k ih => simp only [bind, eval_map, ih]
  | meas X hX m k ih => simp only [bind, eval_meas]; congr 1; funext x; exact ih x f
  | draw X fX nX hX k ih => simp only [bind, eval_draw]; congr 1; funext x; exact ih x f
  | ask j => exact j.elim

theorem eval_comp {Q₁ Q₂ D D' : C} {α : Type} (c : HProg (QIface.empty (C := C)) Q₁ Q₂ α)
    (g : α → (Q₂ ⟶ D)) (h : D ⟶ D') :
    c.eval g ≫ h = c.eval fun a => g a ≫ h := by
  induction c with
  | pure a => rfl
  | map m k ih => simp only [eval_map, Category.assoc, ih]
  | meas X hX m k ih =>
    have := hX
    simp only [eval_meas, AC.Register.case_comp]; congr 1; funext x; exact ih x g
  | draw X fX nX hX k ih =>
    have := fX; have := nX; have := hX
    simp only [eval_draw, sample_comp_hom]; congr 1; funext x; exact ih x g
  | ask j => exact j.elim

theorem eval_whiskerL {L Q₁ Q₂ D : C} {α : Type} (c : HProg (QIface.empty (C := C)) Q₁ Q₂ α)
    (g : α → (Q₂ ⟶ D)) :
    (c.whiskerL L).eval (fun a => L ◁ g a) = L ◁ c.eval g := by
  induction c with
  | pure a => rfl
  | map m k ih => simp only [whiskerL, eval_map, ih, MonoidalCategory.whiskerLeft_comp]
  | meas X hX m k ih =>
    have := hX
    simp only [whiskerL, eval_meas, AC.Register.whiskerLeft_case]
    congr 1; funext x; rw [eval_map, ih x g]
  | draw X fX nX hX k ih =>
    have := fX; have := nX; have := hX
    simp only [whiskerL, eval_draw, whiskerLeft_sample_hom]
    congr 1; funext x; exact ih x g
  | ask j => exact j.elim

theorem eval_whiskerR {Q₁ Q₂ D R : C} {α : Type} (c : HProg (QIface.empty (C := C)) Q₁ Q₂ α)
    (g : α → (Q₂ ⟶ D)) :
    (c.whiskerR R).eval (fun a => g a ▷ R) = c.eval g ▷ R := by
  induction c with
  | pure a => rfl
  | map m k ih => simp only [whiskerR, eval_map, ih, comp_whiskerRight]
  | meas X hX m k ih =>
    have := hX
    simp only [whiskerR, eval_meas, AC.Register.case_whiskerRight]
    congr 1; funext x; rw [eval_map, ih x g]
  | draw X fX nX hX k ih =>
    have := fX; have := nX; have := hX
    simp only [whiskerR, eval_draw, sample_whiskerRight_hom]
    congr 1; funext x; exact ih x g
  | ask j => exact j.elim

end HProg

/-! ## Flat hybrid systems (`HSystem`) -/

/-- **A unified flat hybrid system** (`I = QIface.empty` for resources; general `I` for converters):
one classical state type `S`, one quantum state object `Q`, state `reg C S ⊗ Q`. -/
structure HSystem (I J : QIface C) where
  /-- Classical state type (a plain Lean structure or tuple). -/
  S : Type
  /-- The model can hold `S`. -/
  canS : CanHold C S
  /-- Quantum state object (`𝟙_ C` when purely classical). -/
  Q : C
  /-- Initial state preparation. -/
  init : HProg (QIface.empty (C := C)) (𝟙_ C) Q S
  /-- Port handler. -/
  handle : (j : J.Port) → J.Q j → S → HProg I (J.qInObj j ⊗ Q) (J.qOutObj j ⊗ Q) (J.A j × S)

attribute [instance] HSystem.canS

namespace HSystem

variable {I J K : QIface C}

/-- Initial state morphism `𝟙_ C ⟶ reg C S ⊗ Q`. -/
def initM (sys : HSystem I J) : 𝟙_ C ⟶ AC.reg C sys.S ⊗ sys.Q :=
  sys.init.eval fun s => writeP s sys.Q

/-- Answer program at port `j`. -/
def answer (sys : HSystem I J) (j : J.Port) :
    AC.Prog I.iface (J.iface.In j ⊗ (AC.reg C sys.S ⊗ sys.Q))
      (J.iface.Out j ⊗ (AC.reg C sys.S ⊗ sys.Q)) :=
  AC.Prog.case (J.Q j) (𝟙_ C) (J.qInObj j ⊗ (AC.reg C sys.S ⊗ sys.Q))
    (((packQIso (J.Q j) (J.qIn j)).hom ▷ (AC.reg C sys.S ⊗ sys.Q)) ≫
      (α_ (AC.reg C (J.Q j)) (J.qInObj j) _).hom ≫ (λ_ _).inv) fun q =>
    AC.Prog.case sys.S (J.qInObj j) sys.Q (λ_ _).hom fun s =>
      (sys.handle j q s).toProg fun r =>
        writeQ r.1 (J.qOut j) ⊗ₘ writeP r.2 sys.Q

/-- The core converter a flat hybrid system stands for. -/
@[reducible] def conv (sys : HSystem I J) : AC.Converter I.iface J.iface where
  State := AC.reg C sys.S ⊗ sys.Q
  init := sys.initM
  answer := sys.answer

/-- The core converter relabelled to core interfaces `I₀`, `J₀` (e.g. `I₁ ⊕ᵢ I₂`). -/
@[reducible] def convOn {I₀ J₀ : Interface C} (sys : HSystem I J)
    (mI : Relabel I₀ I.iface) (mJ : Relabel J.iface J₀) : AC.Converter I₀ J₀ where
  State := AC.reg C sys.S ⊗ sys.Q
  init := sys.initM
  answer j :=
    ((sys.answer (mJ.f j)).rename mI).precomp (eqToHom (mJ.hIn j) ▷ (AC.reg C sys.S ⊗ sys.Q))
      |>.comp (.ret (eqToHom (mJ.hOut j).symm ▷ (AC.reg C sys.S ⊗ sys.Q)))

/-- Step morphism of a closed flat hybrid system at port `j`. -/
def stepM (R : HSystem (QIface.empty (C := C)) J) (j : J.Port) :
    J.iface.In j ⊗ (AC.reg C R.S ⊗ R.Q) ⟶ J.iface.Out j ⊗ (AC.reg C R.S ⊗ R.Q) :=
  AC.Register.case (L := 𝟙_ C) (R := J.qInObj j ⊗ (AC.reg C R.S ⊗ R.Q))
    (((packQIso (J.Q j) (J.qIn j)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
      (α_ (AC.reg C (J.Q j)) (J.qInObj j) _).hom ≫ (λ_ _).inv) fun q =>
    AC.Register.case (L := J.qInObj j) (R := R.Q) (λ_ _).hom fun s =>
      (R.handle j q s).eval fun r =>
        writeQ r.1 (J.qOut j) ⊗ₘ writeP r.2 R.Q

/-- The core resource a closed flat hybrid system (`I = QIface.empty`) stands for. -/
@[reducible] def res (R : HSystem (QIface.empty (C := C)) J) : AC.Resource J.iface where
  State := AC.reg C R.S ⊗ R.Q
  init := R.initM
  step := R.stepM

/-- The step of a closed `HSystem` absorbs pinching of its classical state register. -/
theorem pin_step (R : HSystem (QIface.empty (C := C)) J) (j : J.Port) :
    (J.iface.In j ◁ pinReg R.S R.Q) ≫ R.stepM j = R.stepM j := by
  unfold stepM
  rw [AC.Register.comp_case]
  have e : (J.iface.In j ◁ pinReg R.S R.Q) ≫
      ((packQIso (J.Q j) (J.qIn j)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
      (α_ (AC.reg C (J.Q j)) (J.qInObj j) (AC.reg C R.S ⊗ R.Q)).hom ≫ (λ_ _).inv =
      (((packQIso (J.Q j) (J.qIn j)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
        (α_ (AC.reg C (J.Q j)) (J.qInObj j) (AC.reg C R.S ⊗ R.Q)).hom ≫ (λ_ _).inv) ≫
      (𝟙 (𝟙_ C) ⊗ₘ (AC.reg C (J.Q j) ◁ (J.qInObj j ◁ pinReg R.S R.Q))) := by
    simp only [id_tensorHom, Category.assoc]
    rw [whisker_exchange_assoc, ← leftUnitor_inv_naturality, ← associator_naturality_right_assoc]
  rw [e, AC.Register.case_context]
  congr 1; funext q
  simp only [id_tensorHom]
  rw [AC.Register.comp_case]
  have e2 : (𝟙_ C ◁ (J.qInObj j ◁ pinReg R.S R.Q)) ≫ (λ_ _).hom =
      (λ_ _).hom ≫ (J.qInObj j ◁ pinReg R.S R.Q) := by
    rw [leftUnitor_naturality]
  rw [e2, ← AC.Register.comp_case]
  have := whiskerLeft_pinReg_case (C := C) (X := R.S) (J.qInObj j) R.Q _
    (fun s => (R.handle j q s).eval fun r => writeQ r.1 (J.qOut j) ⊗ₘ writeP r.2 R.Q)
  have h2 : (J.qInObj j ◁ pinReg R.S R.Q) ≫
      AC.Register.case (L := J.qInObj j) (R := R.Q) (𝟙 _)
        (fun s => (R.handle j q s).eval fun r => writeQ r.1 (J.qOut j) ⊗ₘ writeP r.2 R.Q) =
      AC.Register.case (L := J.qInObj j) (R := R.Q) (𝟙 _)
        (fun s => (R.handle j q s).eval fun r => writeQ r.1 (J.qOut j) ⊗ₘ writeP r.2 R.Q) := this
  rw [← Category.comp_id (J.qInObj j ◁ pinReg R.S R.Q), ← AC.Register.comp_case, h2,
    AC.Register.comp_case, Category.comp_id]

/-- **One-line step evaluation from written classical inputs and state**: no footprints, no `Vals.split`! -/
theorem step_written (R : HSystem (QIface.empty (C := C)) J) (j : J.Port) (q : J.Q j) (s : R.S) :
    (writeQ q (J.qIn j) ⊗ₘ writeP s R.Q) ≫ R.stepM j =
      (R.handle j q s).eval fun r => writeQ r.1 (J.qOut j) ⊗ₘ writeP r.2 R.Q := by
  unfold stepM
  rw [AC.Register.comp_case]
  have e0 : (writeQ q (J.qIn j) ⊗ₘ writeP s R.Q) ≫
      ((packQIso (J.Q j) (J.qIn j)).hom ▷ (AC.reg C R.S ⊗ R.Q)) =
      writeP q (J.qInObj j) ⊗ₘ writeP s R.Q := by
    rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, writeQ_packQIso_hom, ← tensorHom_def']
  have e1' : (writeP q (J.qInObj j) ⊗ₘ writeP s R.Q) ≫
      (α_ (AC.reg C (J.Q j)) (J.qInObj j) (AC.reg C R.S ⊗ R.Q)).hom ≫ (λ_ _).inv =
      (J.qInObj j ◁ writeP s R.Q) ≫ (λ_ (J.qInObj j ⊗ (AC.reg C R.S ⊗ R.Q))).inv ≫
        (𝟙_ C ◁ ((λ_ _).inv ≫ (AC.Register.point q ▷ (J.qInObj j ⊗ (AC.reg C R.S ⊗ R.Q))))) := by
    unfold writeP
    rw [tensorHom_def']
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal
  rw [← Category.assoc _ ((packQIso _ _).hom ▷ _), e0, e1', ← Category.assoc, ← AC.Register.comp_case,
    AC.Register.case_point]
  simp only [AC.Register.comp_case, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact AC.Register.case_point (C := C) s _

/-- **Pinching the classical state register after `initM` changes nothing.** -/
theorem initM_pin (R : HSystem (QIface.empty (C := C)) J) :
    R.initM ≫ pinReg R.S R.Q = R.initM := by
  unfold initM
  rw [HProg.eval_comp]
  congr 1; funext s; exact writeP_pinReg s R.Q

/-- **Pinching the classical input register before a step changes nothing.** -/
theorem pin_in_step (R : HSystem (QIface.empty (C := C)) J) (j : J.Port) :
    (pinQ (J.Q j) (J.qIn j) ▷ (AC.reg C R.S ⊗ R.Q)) ≫ R.stepM j = R.stepM j := by
  unfold stepM pinQ pinReg readP
  simp only [comp_whiskerRight, Category.assoc]
  rw [AC.Register.case_whiskerRight, AC.Register.case_comp, AC.Register.comp_case]
  have h1 : ∀ q, ((α_ (𝟙_ C) (J.qInObj j) (AC.reg C R.S ⊗ R.Q)).inv ≫ (((λ_ (J.qInObj j)).hom ≫ writeP q (J.qInObj j)) ▷
      (AC.reg C R.S ⊗ R.Q))) ≫ ((packQIso (J.Q j) (J.qIn j)).inv ▷ (AC.reg C R.S ⊗ R.Q)) ≫
      AC.Register.case (L := 𝟙_ C) (R := J.qInObj j ⊗ (AC.reg C R.S ⊗ R.Q))
        (((packQIso (J.Q j) (J.qIn j)).hom ▷ (AC.reg C R.S ⊗ R.Q)) ≫
          (α_ (AC.reg C (J.Q j)) (J.qInObj j) _).hom ≫ (λ_ _).inv) (fun q' =>
          AC.Register.case (L := J.qInObj j) (R := R.Q) (λ_ _).hom fun s =>
            (R.handle j q' s).eval fun r => writeQ r.1 (J.qOut j) ⊗ₘ writeP r.2 R.Q) =
      AC.Register.case (L := J.qInObj j) (R := R.Q) (λ_ _).hom fun s =>
        (R.handle j q s).eval fun r => writeQ r.1 (J.qOut j) ⊗ₘ writeP r.2 R.Q := by
    intro q
    rw [AC.Register.comp_case, AC.Register.comp_case]
    simp only [Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    have e : ((α_ (𝟙_ C) (J.qInObj j) (AC.reg C R.S ⊗ R.Q)).inv ≫ (((λ_ (J.qInObj j)).hom ≫ writeP q (J.qInObj j)) ▷
        (AC.reg C R.S ⊗ R.Q))) ≫ (α_ (AC.reg C (J.Q j)) (J.qInObj j) (AC.reg C R.S ⊗ R.Q)).hom ≫ (λ_ _).inv =
        (𝟙_ C ◁ ((λ_ _).inv ≫ (AC.Register.point q ▷ (J.qInObj j ⊗ (AC.reg C R.S ⊗ R.Q))))) := by
      unfold writeP; monoidal
    rw [← Category.assoc _ (_ ▷ _), e, AC.Register.case_point]
  simp_rw [h1]
  have hL : ((λ_ (AC.reg C (J.Q j) ⊗ J.qInObj j)).inv ▷ (AC.reg C R.S ⊗ R.Q)) ≫
      (α_ (𝟙_ C) (AC.reg C (J.Q j) ⊗ J.qInObj j) (AC.reg C R.S ⊗ R.Q)).hom ≫
      (𝟙_ C ◁ (α_ (AC.reg C (J.Q j)) (J.qInObj j) (AC.reg C R.S ⊗ R.Q)).hom) =
      (α_ (AC.reg C (J.Q j)) (J.qInObj j) (AC.reg C R.S ⊗ R.Q)).hom ≫ (λ_ _).inv := by
    monoidal
  rw [hL]

end HSystem

end ACLang
