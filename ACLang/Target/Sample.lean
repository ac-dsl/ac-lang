/-
# Uniform sampling

`x <-$ uniform X` draws `x` uniformly from a finite register. Classically that is the uniform
distribution; quantumly it is the maximally mixed state of the register — a classical mixture, not a
superposition. The core has no randomness of its own (a model's morphisms may be random), so a model
that supports `uniform` says so with an instance of `Uniform C X`, per type: the register a law is
about must be the model's own.

`sample X g` draws `x` and continues with `g x`. The laws are what a proof by coupling uses:

| law | says |
|---|---|
| `sample_perm` | relabelling the draw along a permutation changes nothing: *the coupling is the proof* |
| `whiskerLeft_sample` | a bystander of a draw is a bystander in every branch |
| `sample_const` | a draw nobody looks at can be dropped |
| `prob_sample` | the acceptance probability of a draw is the average over its values |

`sampleAt` is the combinator generated code uses.
-/
import ACLang.Target.Context
import Mathlib.Algebra.BigOperators.Fin

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Draw from the register prepared by `u`, and continue with the branch for the value drawn. -/
def sampleWith {X : Type} [Register C X] (u : 𝟙_ C ⟶ reg C X) {A D : C} (g : X → (A ⟶ D)) :
    A ⟶ D :=
  Register.case (L := 𝟙_ C) (R := A) ((λ_ A).inv ≫ (u ▷ A) ≫ (λ_ (reg C X ⊗ A)).inv)
    (fun x => (λ_ A).hom ≫ g x)

/-- **Uniform sampling** over the register for `X`, and the laws a coupling uses. -/
class Uniform (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
    (X : Type) [Fintype X] [Nonempty X] [Register C X] where
  /-- The register for `X`, prepared uniformly at random. -/
  unif : 𝟙_ C ⟶ reg C X
  /-- Relabelling the draw along a permutation changes nothing. -/
  sample_perm : ∀ (e : X ≃ X) {A D : C} (g : X → (A ⟶ D)),
    sampleWith unif (fun x => g (e x)) = sampleWith unif g
  /-- A bystander on the left of a draw is a bystander in every branch. -/
  whiskerLeft_sample : ∀ (E : C) {A D : C} (g : X → (A ⟶ D)),
    E ◁ sampleWith unif g = sampleWith unif (fun x => E ◁ g x)
  /-- A draw nobody looks at can be dropped. -/
  sample_const : ∀ {A D : C} (f : A ⟶ D), sampleWith unif (fun _ => f) = f
  /-- The acceptance probability of a draw is the average over the values drawn. -/
  prob_sample : ∀ (g : X → (𝟙_ C ⟶ reg C Bool)),
    Accept.prob (sampleWith unif g) = (∑ x, Accept.prob (g x)) / Fintype.card X

variable [SymmetricCategory C] [Model C]

/-- `sample X g`: draw `x` uniformly from `X`, then do `g x`. -/
def sample (X : Type) [Fintype X] [Nonempty X] [Register C X] [Uniform C X] {A D : C}
    (g : X → (A ⟶ D)) : A ⟶ D :=
  sampleWith (Uniform.unif (C := C) (X := X)) g

/-- Draw uniformly from `X`, and continue with a Lean function of the value drawn. -/
def sampleAt {P : Interface C} (X : Type) [Fintype X] [Nonempty X] [Register C X] [Uniform C X]
    (Γ : List C) {B : C} (k : X → Prog P (ctx Γ) B) : Prog P (ctx Γ) B :=
  (caseAt X [] Γ k).precomp (intro [] Γ (Uniform.unif (C := C) (X := X)))

section laws

variable {X : Type} [Fintype X] [Nonempty X] [Register C X] [Uniform C X]

theorem sample_perm (e : X ≃ X) {A D : C} (g : X → (A ⟶ D)) :
    sample X (fun x => g (e x)) = sample X g :=
  Uniform.sample_perm e g

@[simp] theorem sample_const {A D : C} (f : A ⟶ D) : sample X (fun _ => f) = f :=
  Uniform.sample_const f

theorem prob_sample (g : X → (𝟙_ C ⟶ reg C Bool)) :
    Accept.prob (sample X g) = (∑ x, Accept.prob (g x)) / Fintype.card X :=
  Uniform.prob_sample g

theorem whiskerLeft_sample (E : C) {A D : C} (g : X → (A ⟶ D)) :
    E ◁ sample X g = sample X (fun x => E ◁ g x) :=
  Uniform.whiskerLeft_sample E g

/-- Anything done after every branch can be done after the draw. -/
@[reassoc] theorem sample_comp {A D D' : C} (g : X → (A ⟶ D)) (h : D ⟶ D') :
    sample X g ≫ h = sample X (fun x => g x ≫ h) := by
  simp only [sample, sampleWith, Register.case_comp, Category.assoc]

end laws

end ACLang
