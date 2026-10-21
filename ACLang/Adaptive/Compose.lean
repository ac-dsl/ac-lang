/-
# Composing adaptive claims

A claim's adversary structure is the downward closure of the sets it lists (`downClosure`), which
the composition theorems of adaptive claims need; and a construction against an adversary model may
change its blocking converters up to `≈`, as `ACLang.Target.Compose` does for plain ones.
-/
import ACLang.Target.Compose
import AC.Security.Adaptive

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {HF Z : Interface C}

/-- **The adversary structure a claim writes**: the sets it lists, and every subset of one. Corrupting
fewer parties is never worse, so the structure is closed downwards, as HLM require. -/
def downClosure {ι : Type} (Z : Set (Set ι)) : Set (Set ι) := {t | ∃ z ∈ Z, t ⊆ z}

theorem downClosed_downClosure {ι : Type} (Z : Set (Set ι)) : Prog.DownClosed (· ∈ downClosure Z) :=
  fun _ _ hst ⟨z, hz, htz⟩ => ⟨z, hz, hst.trans htz⟩

theorem downClosed_inter {ι : Type} {Z₁ Z₂ : Set (Set ι)} (h₁ : Prog.DownClosed (· ∈ Z₁))
    (h₂ : Prog.DownClosed (· ∈ Z₂)) : Prog.DownClosed (· ∈ Z₁ ∩ Z₂) :=
  fun _ _ h ht => ⟨h₁ h ht.1, h₂ h ht.2⟩

/-- Against a smaller adversary structure, fewer distinguishers. -/
theorem adaptive_le {ι : Type} {H : Interface C} (ℓ : H.Port → Option ι) {Z Z' : Set (Set ι)}
    (h : Z ⊆ Z') : (AdvModel.Adaptive ℓ Z).le (AdvModel.Adaptive ℓ Z') := by
  rintro _ ⟨X, rfl⟩
  exact ⟨_, ⟨X, rfl⟩, rfl, fun _ D hD =>
    Prog.Within.mono (fun _ ht => ⟨ht.1, h ht.2⟩) (fun _ ht => ⟨ht.1, h ht.2⟩) _ _ hD⟩

/-- A construction against an adversary model may change its blocking converters up to `≈`. -/
theorem AdvConstructs.congr_block {ι : Type} {ER EF : Set ι → Interface C} {𝔄 : AdvModel ι HF}
    {ℓ : HF.Port → Option ι} {RW : ∀ X, Converter Interface.empty (HF ⊕ᵢ ER X)}
    {F : ∀ X, Converter Interface.empty (HF ⊕ᵢ EF X)} {βR : ∀ X, Converter (ER X) Z}
    {βF : ∀ X, Converter (EF X) Z} {σ : ∀ X, Converter (EF X) (ER X)} {εa : Set ι → Err (HF ⊕ᵢ Z)}
    {εs : ∀ X, Err (HF ⊕ᵢ ER X)} (h : AdvConstructs 𝔄 ℓ RW F βR βF σ εa εs)
    {βR' : ∀ X, Converter (ER X) Z} {βF' : ∀ X, Converter (EF X) Z} (hR : ∀ X, βR X ≈ βR' X)
    (hF : ∀ X, βF X ≈ βF' X) : AdvConstructs 𝔄 ℓ RW F βR' βF' σ εa εs :=
  fun p hp => ConstructsAgainst.congr_block (h p hp) (hR p.1) (hF p.1)

end ACLang
