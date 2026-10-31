/-
# Active corruption, justified: the theorems

**Both readings are equivalent** (`engineP_equiv`): the programmed engine is the default one with
`κ` on the outside, on the party's own ports alone, the adversary face passing it by. `κ` keeps the
programmed answer and watches the corruption port go by; once the party is actively corrupted, it
answers the party's questions itself.

**Whole protocols.** Each `κ` touches only its party's honest ports, so the `κ`s of a protocol's
parties pull out of it (`ACLang.Adaptive.Regroup`): the programmed protocol is the default one with one
converter `π.takeover` on top, and so is the programmed ideal world. `π.takeover` passes corruptions
on, so a distinguisher against the programmed reading is one against the default reading with
`π.takeover` absorbed, at the same advantage (`AdvConstructs.takeover`). Every claim against adaptive
corruption therefore comes with `c.programmed`: it holds in the programmed reading as soon as it
holds.
-/
import ACLang.Adaptive.Takeover.Defs
import ACLang.Adaptive.Regroup.Basic
import ACLang.Target.Simulate.Basic

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

variable {I O A : CIface C} [DecidableEq O.Port] [CanHold C (Reply O)] [CanHold C (List (Event O))]

/-! ## Between the readings

A simulation (`SimulationBeside.equiv`): a map of states, and an equation between Lean code at every
port, which `simp` checks case by case. -/

/-- **The programmed reading is the default one, with `κ` on the outside.** -/
theorem engineP_equiv {S : Type} [CanHold C S] (ans : ∀ j, O.Q j → S → Eff I (O.A j × S))
    (active : Bool) (dflt : ∀ j, O.A j) (below : Eff I Unit)
    (adv : ∀ a, A.Q a → S → Bool → List (Event O) → Eff I (A.A a × S))
    (init : Eff (CIface.empty (C := C)) S) :
    (engineP ans active dflt below adv).conv (engineInitP init) ≈
      ((engine ans (activeAns active dflt) below adv).conv (engineInit init)).comp
        ((takeover active dflt).beside A takeoverInit) := by
  refine SimulationBeside.equiv ⟨fun ⟨v, c, hist, r, ()⟩ => ((r, c, ()), (v, c, hist, ())),
    (by simp [engineInitP, engineInit, takeoverInit]), ?_, ?_⟩
  · rintro ((j | ⟨⟩) | j) q ⟨v, c, hist, r, ⟨⟩⟩
    all_goals first | (change O.Q _ at q) | (cases q) | (change O.A _ at q)
    all_goals cases c <;> cases active <;>
      simp [engineP, engine, activeAns, takeover, Eff.query, Eff.interp, CIface.Handler.restrictL]
  · rintro a q ⟨v, c, hist, r, ⟨⟩⟩
    simp [engineP, engine]

/-! ## Whole protocols

A protocol's programmed reading is its corruptible parties' engines programmed, and so is its ideal
world's: each is the default one with its parties' `κ` on top (`programmed_equiv`,
`watchedProgrammed_equiv`). Pulled out of the protocol (`Unzips.slide`), they make one converter `K`
on the honest ports, the same on both sides, which passes corruptions on (`takeover_transparent`). A
distinguisher against the programmed reading is one against the default reading with `K` absorbed
(`AdvConstructs.takeover`). -/

omit [DecidableEq O.Port] [CanHold C (Reply O)] [CanHold C (List (Event O))] in
/-- A converter beside the ports it passes on is regrouped as it is. -/
theorem unzips_beside {M O' : CIface C} {T : List (RegTy C)} (A : CIface C)
    (init : Eff (CIface.empty (C := C)) (Vals T)) (h : CIface.Handler M O' T) :
    Unzips (h.beside A init) (h.conv init) A.iface (CIface.sumRelabel M A) (CIface.sumRelabel' O' A) :=
  Converter.Equiv.refl _

omit [DecidableEq O.Port] [CanHold C (List (Event O))] in
/-- **`κ` passes corruptions on**: it corrupts the party below when the party is corrupted, and
nobody otherwise. -/
theorem takeover_transparent {ι : Type} [DecidableEq O.Port] (p : ι) (active : Bool) (dflt : ∀ j, O.A j) :
    ((takeover active dflt).conv takeoverInit).Transparent (Sum.elim (fun _ => none) fun _ => some p)
      (Sum.elim (Sum.elim (fun _ => none) fun _ => some p) fun _ => none) := by
  refine CIface.Handler.conv_transparent (I := O.sum CIface.corruption)
    (O := (O.sum CIface.corruption).sum O.program) _ _ _ ?_
  rintro ((j | u) | j) q ⟨r, c, ⟨⟩⟩
  · change O.Q j at q
    simp only [takeover]
    split
    · trivial
    · exact Eff.AsksOnly.bind (by simp [lab, Eff.asksOnly_query]) fun _ => trivial
  · cases u; cases q
    exact Eff.AsksOnly.bind ((Eff.asksOnly_query _ _).2 (by simp [lab])) fun _ => trivial
  · trivial

variable {HR HU P Q Q' Ad Pr E : Interface C}

omit [Classical C] [DecidableEq O.Port] [CanHold C (Reply O)] in
/-- **A layer of parties, programmed**: if the parties' engines are the default ones followed by
`κ`s (`hpar`), and the `κ`s regrouped are `K` on the honest ports (`hslide`), the layer is the
default one followed by `K`. -/
theorem layer_takeover {s : Relabel HR Q} {pα' : Converter Q Q'} {pα : Converter Q P}
    {pκ : Converter P Q'} {g : Relabel P (HU ⊕ᵢ Ad)} {g' : Relabel Q' (HU ⊕ᵢ (Pr ⊕ᵢ Ad))}
    {K : Converter HU (HU ⊕ᵢ Pr)} (hpar : pα' ≈ pα.comp pκ)
    (hslide : pκ.comp (Converter.relay g') ≈ (Converter.relay g).comp (K.act Ad)) :
    (Converter.relay s).comp (pα'.comp (Converter.relay g')) ≈
      ((Converter.relay s).comp (pα.comp (Converter.relay g))).comp (K.act Ad) :=
  Converter.q_eq_q.1 (by
    have h₁ := Converter.q_eq_q.2 hpar
    have h₂ := Converter.q_eq_q.2 hslide
    simp only [Converter.q_comp] at h₁ h₂ ⊢
    rw [h₁, Category.assoc, h₂]
    simp only [Category.assoc])

omit [Classical C] [DecidableEq O.Port] [CanHold C (Reply O)] in
/-- **A world, programmed**: a layer followed by `K` on top of a system is the world followed by
`K`, the adversarial ports regrouped. -/
theorem world_takeover (W : Converter Interface.empty (HR ⊕ᵢ E)) {ρ : Converter HR (HU ⊕ᵢ Ad)}
    {ρ' : Converter HR (HU ⊕ᵢ (Pr ⊕ᵢ Ad))} {K : Converter HU (HU ⊕ᵢ Pr)}
    (h : ρ' ≈ ρ.comp (K.act Ad)) :
    (W.realWorld ρ').comp (Converter.parR HU (Converter.relay (Relabel.assoc Pr Ad E))) ≈
      (W.realWorld ρ).realWorld K := by
  refine Converter.q_eq_q.1 ?_
  simp only [Converter.realWorld, Converter.act, Converter.q_comp, Converter.q_parL,
    Converter.q_parR, ← q_assoc_hom]
  rw [show ρ'.q = _ from Converter.q_eq_q.2 h]
  simp only [Converter.act, Converter.q_comp, Converter.q_parL, ← q_assoc_hom, comp_whiskerRight,
    Category.assoc]
  monoidal

section transfer

omit [Classical C]

variable {ι : Type} {HF Z Pr : Interface C} {ER EF : Set ι → Interface C} {ℓ : HF.Port → Option ι}
  {Zs : Set (Set ι)} {RW : ∀ X, Converter Interface.empty (HF ⊕ᵢ ER X)}
  {F : ∀ X, Converter Interface.empty (HF ⊕ᵢ EF X)} {βR : ∀ X, Converter (ER X) Z}
  {βF : ∀ X, Converter (EF X) Z} {σ : ∀ X, Converter (EF X) (ER X)} {εa : Set ι → Err (HF ⊕ᵢ Z)}
  {εs : ∀ X, Err (HF ⊕ᵢ ER X)}

omit [DecidableEq O.Port] [CanHold C (Reply O)] in
/-- **Security in the default reading is security in the programmed one.** If `K` passes corruptions
on, a construction of `F` from `RW` against adaptive corruption is one of `F` with `K` on top from
`RW` with `K` on top: the simulator passes the programming on, and a distinguisher against the
programmed reading has the same advantage as against the default one, with `K` absorbed. -/
theorem AdvConstructs.takeover (hZ : Prog.DownClosed (· ∈ Zs)) {K : Converter HF (HF ⊕ᵢ Pr)}
    (hK : K.Transparent ℓ (honestLabels ℓ Pr))
    (h : AdvConstructs (AdvModel.Adaptive ℓ Zs) ℓ RW F βR βF σ εa εs)
    {RW' : ∀ X, Converter Interface.empty (HF ⊕ᵢ (Pr ⊕ᵢ ER X))}
    {F' : ∀ X, Converter Interface.empty (HF ⊕ᵢ (Pr ⊕ᵢ EF X))}
    (hR : ∀ X, RW' X ≈ (RW X).realWorld K) (hF : ∀ X, F' X ≈ (F X).realWorld K) :
    AdvConstructs (ER := fun X => Pr ⊕ᵢ ER X) (EF := fun X => Pr ⊕ᵢ EF X)
      (AdvModel.Adaptive ℓ Zs) ℓ RW' F'
      (fun X => (Converter.parR Pr (βR X)).comp (idleBeside Pr Z))
      (fun X => (Converter.parR Pr (βF X)).comp (idleBeside Pr Z)) (fun X => Converter.parR Pr (σ X))
      (fun X D => εa X (((K.act Z).comp (Converter.parR HF (idleBeside Pr Z))).comp D))
      (fun X D => εs X ((K.act (ER X)).comp D)) := by
  rintro _ ⟨X, rfl⟩
  have h₁ := h _ ⟨X, rfl⟩
  refine ⟨fun D hD => ?_, fun D hD => ?_⟩
  · refine dist_le_of_reindex (h₁.availability _ (hD.comp (hK.act.comp
      (Converter.Transparent.parR (Converter.transparent_none _))) downClosed_empty)) ?_ ?_
    · simp only [Converter.q_comp, Converter.q_eq_q.2 (hR X), Converter.realWorld, Converter.q_parR]
      sysq; simp only [act_natural_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange,
        MonoidalCategory.whiskerLeft_comp_assoc]
    · simp only [Converter.q_comp, Converter.q_eq_q.2 (hF X), Converter.realWorld, Converter.q_parR]
      sysq; simp only [act_natural_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange,
        MonoidalCategory.whiskerLeft_comp_assoc]
  · refine dist_le_of_reindex (h₁.security _ (hD.comp hK.act (downClosed_adaptive hZ))) ?_ ?_
    · simp only [Converter.q_comp, Converter.q_eq_q.2 (hF X), Converter.realWorld, Converter.q_parR]
      sysq; simp only [act_natural]
    · simp only [Converter.q_comp, Converter.q_eq_q.2 (hR X), Converter.realWorld,
        Converter.q_id_parL, Category.comp_id]

end transfer

end ACLang
