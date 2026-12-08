/-
# Test fixture: the classical model, the Kleisli category of `PMF`

Objects are types; a morphism `X ⟶ Y` is a Markov kernel `X → PMF Y`. Every type is a register, and
`case` draws, then branches. The model proper, and what classical code means in it, is ac-classical's
(`ACClassical.KlPMF`); ac-classical depends on ac-lang, so ac-lang's tests elaborate in this copy.
-/
import AC
import ACLang.Target.Classical
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace ACLangTest

/-- The Kleisli category of `PMF`: types and Markov kernels. An object wraps a type, so that it
does not inherit the category of types' instances. -/
structure KlPMF : Type 1 where
  /-- The type an object stands for. -/
  of ::
  /-- The underlying type. -/
  carrier : Type

namespace KlPMF

instance : CoeSort KlPMF Type := ⟨KlPMF.carrier⟩

instance : Category KlPMF where
  Hom X Y := X → PMF Y
  id _ := PMF.pure
  comp f g x := (f x).bind g
  id_comp f := by funext x; exact PMF.pure_bind _ _
  comp_id f := by funext x; exact PMF.bind_pure _
  assoc f g h := by funext x; exact PMF.bind_bind _ _ _

/-- A kernel, as a morphism. -/
def ofKernel {X Y : KlPMF} (f : X → PMF Y) : X ⟶ Y := f

/-- A morphism, as a kernel. -/
def kernel {X Y : KlPMF} (f : X ⟶ Y) : X → PMF Y := f

@[ext] theorem hom_ext {X Y : KlPMF} {f g : X ⟶ Y} (h : ∀ x, kernel f x = kernel g x) :
    f = g := funext h

@[simp] theorem kernel_ofKernel {X Y : KlPMF} (f : X → PMF Y) : kernel (ofKernel f) = f := rfl

@[simp] theorem kernel_id (X : KlPMF) (x : X) : kernel (𝟙 X) x = PMF.pure x := rfl

@[simp] theorem kernel_comp {X Y Z : KlPMF} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    kernel (f ≫ g) x = (kernel f x).bind (kernel g) := rfl

@[simp] theorem kernel_comp' {X Y Z : KlPMF} (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernel (f ≫ g) = fun x => (kernel f x).bind (kernel g) := rfl

/-- The structure maps are deterministic: the Dirac kernel of a function. -/
def det {X Y : KlPMF} (f : X → Y) : X ⟶ Y := fun x => PMF.pure (f x)

@[simp] theorem kernel_det {X Y : KlPMF} (f : X → Y) (x : X) : kernel (det f) x = PMF.pure (f x) :=
  rfl

@[simp] theorem kernel_det' {X Y : KlPMF} (f : X → Y) : kernel (det f) = fun x => PMF.pure (f x) :=
  rfl

@[simp] theorem det_comp_det {X Y Z : KlPMF} (f : X → Y) (g : Y → Z) :
    det f ≫ det g = det (g ∘ f) := by
  refine hom_ext fun x => ?_; simp [PMF.pure_bind]

/-- The isomorphism given by an equivalence of types. -/
def detIso {X Y : KlPMF} (e : X ≃ Y) : X ≅ Y where
  hom := det ⇑e
  inv := det ⇑e.symm
  hom_inv_id := by refine hom_ext fun x => ?_; simp
  inv_hom_id := by refine hom_ext fun x => ?_; simp

instance : MonoidalCategoryStruct KlPMF where
  tensorObj X Y := of (X × Y)
  whiskerLeft _ _ _ f p := (f p.2).bind fun b => PMF.pure (p.1, b)
  whiskerRight f _ p := (f p.1).bind fun a => PMF.pure (a, p.2)
  tensorHom f g p := (f p.1).bind fun a => (g p.2).bind fun b => PMF.pure (a, b)
  tensorUnit := of PUnit
  associator X Y Z := detIso (Equiv.prodAssoc X Y Z)
  leftUnitor X := detIso (Equiv.punitProd X)
  rightUnitor X := detIso (Equiv.prodPUnit X)

@[simp] theorem kernel_whiskerLeft (X : KlPMF) {Y Y' : KlPMF} (f : Y ⟶ Y') (p : (X ⊗ Y : KlPMF)) :
    kernel (X ◁ f) p = (kernel f p.2).bind fun b => PMF.pure (p.1, b) := rfl

@[simp] theorem kernel_whiskerRight {X X' : KlPMF} (f : X ⟶ X') (Y : KlPMF) (p : (X ⊗ Y : KlPMF)) :
    kernel (f ▷ Y) p = (kernel f p.1).bind fun a => PMF.pure (a, p.2) := rfl

@[simp] theorem kernel_tensorHom {X X' Y Y' : KlPMF} (f : X ⟶ X') (g : Y ⟶ Y')
    (p : (X ⊗ Y : KlPMF)) :
    kernel (f ⊗ₘ g) p = (kernel f p.1).bind fun a => (kernel g p.2).bind fun b => PMF.pure (a, b) :=
  rfl

@[simp] theorem kernel_associator_hom (X Y Z : KlPMF) (p : ((X ⊗ Y) ⊗ Z : KlPMF)) :
    kernel (α_ X Y Z).hom p = PMF.pure (p.1.1, (p.1.2, p.2)) := rfl

@[simp] theorem kernel_associator_inv (X Y Z : KlPMF) (p : (X ⊗ (Y ⊗ Z) : KlPMF)) :
    kernel (α_ X Y Z).inv p = PMF.pure ((p.1, p.2.1), p.2.2) := rfl

@[simp] theorem kernel_leftUnitor_hom (X : KlPMF) (p : (𝟙_ KlPMF ⊗ X : KlPMF)) :
    kernel (λ_ X).hom p = PMF.pure p.2 := rfl

@[simp] theorem kernel_leftUnitor_inv (X : KlPMF) (x : X) :
    kernel (λ_ X).inv x = PMF.pure (PUnit.unit, x) := rfl

@[simp] theorem kernel_rightUnitor_hom (X : KlPMF) (p : (X ⊗ 𝟙_ KlPMF : KlPMF)) :
    kernel (ρ_ X).hom p = PMF.pure p.1 := rfl

@[simp] theorem kernel_rightUnitor_inv (X : KlPMF) (x : X) :
    kernel (ρ_ X).inv x = PMF.pure (x, PUnit.unit) := rfl

@[simp] theorem kernel_whiskerLeft' (X : KlPMF) {Y Y' : KlPMF} (f : Y ⟶ Y') :
    kernel (X ◁ f) = fun p => (kernel f p.2).bind fun b => PMF.pure (p.1, b) := rfl

@[simp] theorem kernel_whiskerRight' {X X' : KlPMF} (f : X ⟶ X') (Y : KlPMF) :
    kernel (f ▷ Y) = fun p => (kernel f p.1).bind fun a => PMF.pure (a, p.2) := rfl

instance : MonoidalCategory KlPMF where
  tensorHom_def f g := by refine hom_ext fun p => ?_; simp [PMF.pure_bind, PMF.bind_bind]
  id_tensorHom_id X Y := by refine hom_ext fun p => ?_; simp [PMF.pure_bind]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    refine hom_ext fun p => ?_
    simp only [kernel_comp, kernel_tensorHom, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    exact PMF.bind_comm _ _ _
  whiskerLeft_id X Y := by refine hom_ext fun p => ?_; simp [PMF.pure_bind]
  id_whiskerRight X Y := by refine hom_ext fun p => ?_; simp [PMF.pure_bind]
  associator_naturality f₁ f₂ f₃ := by refine hom_ext fun p => ?_; simp [PMF.pure_bind, PMF.bind_bind]
  leftUnitor_naturality f := by refine hom_ext fun p => ?_; simp [PMF.pure_bind, PMF.bind_pure, PMF.bind_bind]
  rightUnitor_naturality f := by refine hom_ext fun p => ?_; simp [PMF.pure_bind, PMF.bind_pure, PMF.bind_bind]
  pentagon W X Y Z := by refine hom_ext fun p => ?_; simp [PMF.pure_bind]
  triangle X Y := by refine hom_ext fun p => ?_; simp [PMF.pure_bind]

/-- Swapping the two components. -/
def swapIso (X Y : KlPMF) : X ⊗ Y ≅ Y ⊗ X where
  hom := det fun (p : (X ⊗ Y : KlPMF)) => ((p.2, p.1) : (Y ⊗ X : KlPMF))
  inv := det fun (p : (Y ⊗ X : KlPMF)) => ((p.2, p.1) : (X ⊗ Y : KlPMF))
  hom_inv_id := by refine hom_ext fun p => ?_; simp
  inv_hom_id := by refine hom_ext fun p => ?_; simp

@[simp] theorem kernel_swapIso_hom (X Y : KlPMF) (p : (X ⊗ Y : KlPMF)) :
    kernel (swapIso X Y).hom p = PMF.pure ((p.2, p.1) : (Y ⊗ X : KlPMF)) := rfl

@[simp] theorem kernel_swapIso_inv (X Y : KlPMF) (p : (Y ⊗ X : KlPMF)) :
    kernel (swapIso X Y).inv p = PMF.pure ((p.2, p.1) : (X ⊗ Y : KlPMF)) := rfl

instance : SymmetricCategory KlPMF where
  braiding := swapIso
  braiding_naturality_right X Y Z f := by refine hom_ext fun p => ?_; simp [PMF.pure_bind, PMF.bind_bind]
  braiding_naturality_left f Z := by refine hom_ext fun p => ?_; simp [PMF.pure_bind, PMF.bind_bind]
  hexagon_forward X Y Z := by refine hom_ext fun p => ?_; simp [PMF.pure_bind]
  hexagon_reverse X Y Z := by refine hom_ext fun p => ?_; simp [PMF.pure_bind]
  symmetry X Y := by refine hom_ext fun p => ?_; simp [PMF.pure_bind]

@[simp] theorem kernel_braiding_hom (X Y : KlPMF) (p : (X ⊗ Y : KlPMF)) :
    kernel (β_ X Y).hom p = PMF.pure ((p.2, p.1) : (Y ⊗ X : KlPMF)) := rfl

@[simp] theorem kernel_braiding_inv (X Y : KlPMF) (p : (Y ⊗ X : KlPMF)) :
    kernel (β_ X Y).inv p = PMF.pure ((p.2, p.1) : (X ⊗ Y : KlPMF)) := rfl

/-- A distribution on one point is that point. -/
theorem eq_pure_punit (p : PMF PUnit) : p = PMF.pure PUnit.unit := by
  ext u
  cases u
  have h := p.tsum_coe
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h
  simpa [PMF.pure_apply] using h

instance : AC.Affine KlPMF where
  discard _ := det fun _ => PUnit.unit
  discard_unique f := by refine hom_ext fun x => ?_; exact eq_pure_punit _

/-- Branching on a register: draw, then run the branch the value selects. -/
def caseK {X : Type} {A L R D : KlPMF} (f : A ⟶ L ⊗ (of X ⊗ R)) (g : X → (L ⊗ R ⟶ D)) :
    A ⟶ D :=
  fun a => (kernel f a).bind fun p => kernel (g p.2.1) (p.1, p.2.2)

@[simp] theorem kernel_caseK {X : Type} {A L R D : KlPMF} (f : A ⟶ L ⊗ (of X ⊗ R))
    (g : X → (L ⊗ R ⟶ D)) (a : A) :
    kernel (caseK f g) a = (kernel f a).bind fun p => kernel (g p.2.1) (p.1, p.2.2) := rfl

@[simp] theorem kernel_caseK' {X : Type} {A L R D : KlPMF} (f : A ⟶ L ⊗ (of X ⊗ R))
    (g : X → (L ⊗ R ⟶ D)) :
    kernel (caseK f g) = fun a => (kernel f a).bind fun p => kernel (g p.2.1) (p.1, p.2.2) := rfl

/-- Every type is a register: `case` draws, then branches on the value. -/
instance (X : Type) : AC.Register KlPMF X where
  obj := of X
  point x := det fun _ => x
  case f g := caseK f g
  case_point x g := by refine hom_ext fun p => ?_; simp [PMF.pure_bind]
  comp_case k f g := by refine hom_ext fun a => ?_; simp [PMF.bind_bind]
  case_comp f g h := by refine hom_ext fun a => ?_; simp [PMF.bind_bind]
  case_context f l r g := by
    refine hom_ext fun a => ?_; simp [PMF.pure_bind, PMF.bind_bind]
  whiskerLeft_case E f g := by
    refine hom_ext fun p => ?_; simp [PMF.pure_bind, PMF.bind_bind]
  case_whiskerRight E f g := by
    refine hom_ext fun p => ?_; simp [PMF.pure_bind, PMF.bind_bind]

@[simp] theorem register_case {X : Type} {A L R D : KlPMF}
    (f : A ⟶ L ⊗ (AC.reg KlPMF X ⊗ R)) (g : X → (L ⊗ R ⟶ D)) :
    AC.Register.case f g = caseK f g := rfl

/-- The probability that a verdict is `true`. -/
instance : AC.Accept KlPMF where
  prob p := (kernel p PUnit.unit true).toReal
  prob_nonneg _ := ENNReal.toReal_nonneg
  prob_le_one p := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)

instance : AC.Model KlPMF where

end KlPMF

end ACLangTest

namespace ACLangTest.KlPMF

/-- Preparing a value is the point mass at it. -/
@[simp] theorem kernel_point {X : Type} (x : X) (u : PUnit) :
    kernel (AC.Register.point (C := KlPMF) x) u = PMF.pure x := rfl

/-- The uniform register. -/
def unifK (X : Type) [Fintype X] [Nonempty X] : 𝟙_ KlPMF ⟶ AC.reg KlPMF X :=
  fun _ => PMF.uniformOfFintype X

@[simp] theorem kernel_unifK (X : Type) [Fintype X] [Nonempty X] (u : PUnit) :
    kernel (unifK X) u = PMF.uniformOfFintype X := rfl

/-- A draw from a register prepared by `u` is a `bind` against `u`'s distribution. -/
@[simp] theorem kernel_sampleWith {X : Type} (u : 𝟙_ KlPMF ⟶ AC.reg KlPMF X) {A D : KlPMF}
    (g : X → (A ⟶ D)) (a : A) :
    kernel (ACLang.sampleWith u g) a = (kernel u PUnit.unit).bind fun x => kernel (g x) a := by
  simp [ACLang.sampleWith, PMF.bind_bind, PMF.pure_bind]

theorem bind_uniform_equiv {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (e : X ≃ Y) {Z : Type} (h : Y → PMF Z) :
    (PMF.uniformOfFintype X).bind (fun x => h (e x)) = (PMF.uniformOfFintype Y).bind h := by
  ext z
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_congr e]
  exact Equiv.sum_comp e (fun y => (Fintype.card Y : ENNReal)⁻¹ * h y z)

theorem bind_uniform_prod {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {Z : Type} (h : X × Y → PMF Z) :
    (PMF.uniformOfFintype (X × Y)).bind h =
      (PMF.uniformOfFintype X).bind fun x => (PMF.uniformOfFintype Y).bind fun y => h (x, y) := by
  ext z
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_prod,
    Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]

instance (X : Type) [Fintype X] [Nonempty X] : ACLang.Uniform KlPMF X where
  unif := unifK X
  sample_perm e {_ _} g := by
    refine hom_ext fun a => ?_
    simp only [kernel_sampleWith, kernel_unifK]
    exact bind_uniform_equiv e (fun y => kernel (g y) a)
  whiskerLeft_sample E {_ _} g := by
    refine hom_ext fun p => ?_
    simp [PMF.bind_bind]
  sample_const f := by
    refine hom_ext fun a => ?_
    simp
  prob_sample g := by
    show (kernel (ACLang.sampleWith (unifK _) g) PUnit.unit true).toReal = _
    simp only [kernel_sampleWith, kernel_unifK, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)), Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply (α := X) x, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, inv_mul_eq_div]
    rfl

@[simp] theorem kernel_sample {X : Type} [Fintype X] [Nonempty X] {A D : KlPMF}
    (g : X → (A ⟶ D)) (a : A) :
    kernel (ACLang.sample X g) a = (PMF.uniformOfFintype X).bind fun x => kernel (g x) a :=
  kernel_sampleWith _ g a

end ACLangTest.KlPMF

namespace ACLangTest.KlPMF

/-- The classical model holds every type, in its own register, and draws every finite one
uniformly. -/
instance : ACLang.Classical KlPMF where
  Can _ := True
  register X _ := inferInstanceAs (AC.Register KlPMF X)
  uniform X _ _ _ := inferInstanceAs (ACLang.Uniform KlPMF X)
  canUnit := trivial
  canBool := trivial
  canOption _ _ := trivial
  canProd _ _ _ _ := trivial
  canEquiv _ _ := trivial

instance (X : Type) : ACLang.CanHold KlPMF X := ⟨trivial⟩

end ACLangTest.KlPMF

end
