/-
# Retargeting availability

Pipelines compose claims with the core's `seq`, `par` and `frame`. `seq` needs the first claim's
target-side blocking converter to be the second's assumed-side one, and a claim's assumed side ends
in an adapter to its target's benign outside. So at each `;` the first claim is **retargeted** by
the adapter the second needs: both of its blocking converters are followed by `ζ`, and availability
holds with its error read at the distinguisher with `ζ` absorbed.

A claim's adversary structure is the downward closure of the sets it lists (`downClosure`), which
the composition theorems of adaptive claims need.

Composites put their blocking converters in other but equal shapes — `(β₁ ; ζ₁) ‖ (β₂ ; ζ₂)` against
`(β₁ ‖ β₂) ; (ζ₁ ‖ ζ₂)` — so a construction may also change its blocking converters up to `≈`
(`congr_block`), which `sysq` proves.
-/
import AC.Security.Adaptive

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {HR ER HF EF Z Z' : Interface C} {R : Converter Interface.empty (HR ⊕ᵢ ER)}
  {π : Converter HR HF} {F : Converter Interface.empty (HF ⊕ᵢ EF)} {βR : Converter ER Z}
  {βF : Converter EF Z} {σ : Converter EF ER} {εa : Err (HF ⊕ᵢ Z)} {εs : Err (HF ⊕ᵢ ER)}
  {𝒟a : Set (Distinguisher (HF ⊕ᵢ Z))} {𝒟s : Set (Distinguisher (HF ⊕ᵢ ER))}

/-- What an implication concludes: a composite claim's statement, read off its proof. -/
abbrev concl {P Q : Prop} (_ : P → Q) : Prop := Q

/-- **Retarget** a construction's benign outside along `ζ`. -/
theorem ConstructsAgainst.retarget (h : ConstructsAgainst 𝒟a 𝒟s R π F βR βF σ εa εs)
    (ζ : Converter Z Z') {𝒟a' : Set (Distinguisher (HF ⊕ᵢ Z'))}
    (ca : ∀ D ∈ 𝒟a', (Converter.parR HF ζ).comp D ∈ 𝒟a := by simp) :
    ConstructsAgainst 𝒟a' 𝒟s R π F (βR.comp ζ) (βF.comp ζ) σ
      (fun D => εa ((Converter.parR HF ζ).comp D)) εs where
  availability D hD := dist_le_of_reindex (h.availability _ (ca D hD)) (by sysq) (by sysq)
  security := h.security

/-- A construction's blocking converters may be changed up to `≈`. -/
theorem ConstructsAgainst.congr_block (h : ConstructsAgainst 𝒟a 𝒟s R π F βR βF σ εa εs)
    {βR' : Converter ER Z} {βF' : Converter EF Z} (hR : βR ≈ βR') (hF : βF ≈ βF') :
    ConstructsAgainst 𝒟a 𝒟s R π F βR' βF' σ εa εs where
  availability D hD := dist_le_of_q (h.availability D hD) (by simp [Converter.q_eq_q.2 hR])
    (by simp [Converter.q_eq_q.2 hF])
  security := h.security

/-! ## Adversary structures -/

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
