/-
# Converters side by side, regrouped

A protocol is its parties' converters side by side, their ports regrouped by relays. When each
party's converter is itself a converter `Kₚ` on part of its ports, beside the rest `Lₚ`, the whole is
the converters `Kₚ` side by side beside all the `Lₚ`, regrouped (`Unzips.par`). That is how a
converter on the parties' honest ports alone is pulled out of a protocol (`ACLang.Adaptive.Takeover`).

`Unzips β K L u u'` says `β` is `K` beside `L`, up to the relays `u`, `u'`. Relays only move ports, so
the regrouping is checked port by port (`Unzips.congr`).
-/
import AC.SysQ
import AC.Security.Defs

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {P Q X Y L P' Q' X' Y' L' : Interface C}

/-- A relay that moves no port is the identity. -/
theorem q_relay_eq_id {m : Relabel P P} (h : ∀ j, m.f j = j) : (Converter.relay m).q = 𝟙 P.q :=
  (q_relay_congr (m' := Relabel.id P) h).trans (Converter.q_eq_q.2 (Converter.Hom.equiv
    { h := 𝟙 _, init := by simp, answer := fun R j => by simp [run] }))

/-- Relays side by side are the relay of the two relabellings side by side. -/
theorem q_relay_sum (m : Relabel P Q) (m' : Relabel P' Q') :
    (Converter.relay (m.sum m')).q = (Converter.relay m).q ⊗ₘ (Converter.relay m').q := by
  rw [tensorHom_def, q_parL_relay, q_parR_relay, q_relay_comp]
  exact q_relay_congr (by rintro (j | j) <;> rfl)

/-- `β` is `K` beside `L`, its ports regrouped by `u` and `u'`. -/
def Unzips (β : Converter P Q) (K : Converter X Y) (L : Interface C) (u : Relabel P (X ⊕ᵢ L))
    (u' : Relabel (Y ⊕ᵢ L) Q) : Prop :=
  β ≈ (Converter.relay u).comp ((K.parL L).comp (Converter.relay u'))

/-- `K` beside `L` is itself. -/
theorem unzips_parL (K : Converter X Y) (L : Interface C) :
    Unzips (K.parL L) K L (Relabel.id _) (Relabel.id _) :=
  Converter.q_eq_q.1 (by simp [Converter.q_comp, q_relay_eq_id])

/-- A converter, beside nothing. -/
theorem unzips_self (K : Converter X Y) :
    Unzips K K Interface.empty (Relabel.rightUnitorInv X) (Relabel.rightUnitor Y) := by
  have hρ : (Converter.relay (Relabel.rightUnitor Y)).q = (ρ_ Y.q).hom :=
    (Iso.inv_comp_eq_id _).1 (by
      rw [← q_rightUnitorInv, q_relay_comp]; exact q_relay_eq_id fun _ => rfl)
  refine Converter.q_eq_q.1 ?_
  rw [Converter.q_comp, Converter.q_comp, Converter.q_parL, q_rightUnitorInv, hρ]
  exact (by simp : K.q = (ρ_ X.q).inv ≫ K.q ▷ 𝟙_ _ ≫ (ρ_ Y.q).hom)

/-- **Side by side, regrouped.** Two converters, each some `K` beside some `L`: the two `K` side by
side, beside the two `L`. -/
theorem Unzips.par {β : Converter P Q} {β' : Converter P' Q'} {K : Converter X Y}
    {K' : Converter X' Y'} {u : Relabel P (X ⊕ᵢ L)} {v : Relabel (Y ⊕ᵢ L) Q}
    {u' : Relabel P' (X' ⊕ᵢ L')} {v' : Relabel (Y' ⊕ᵢ L') Q'} (h : Unzips β K L u v)
    (h' : Unzips β' K' L' u' v') :
    Unzips (β.par β') (K.par K') (L ⊕ᵢ L') ((u.sum u').comp (Relabel.mid X L X' L'))
      ((Relabel.mid Y Y' L L').comp (v.sum v')) := by
  refine Converter.q_eq_q.1 ?_
  have hμ : tensorμ X.q L.q X'.q L'.q ≫ tensorμ X.q X'.q L.q L'.q = 𝟙 _ := by
    rw [← q_relay_mid, ← q_relay_mid, q_relay_comp]
    exact q_relay_eq_id (by rintro ((x | l) | (x' | l')) <;> rfl)
  have hK : ((K.par K').parL (L ⊕ᵢ L')).q = (K.q ⊗ₘ K'.q) ▷ (L.q ⊗ L'.q) := by
    rw [Converter.q_parL, Converter.q_par]; rfl
  rw [Converter.q_par, Converter.q_eq_q.2 h, Converter.q_eq_q.2 h']
  conv_rhs => rw [Converter.q_comp, Converter.q_comp, hK]
  simp only [Converter.q_comp, Converter.q_parL, ← q_relay_comp, q_relay_sum, q_relay_mid,
    Category.assoc, tensorμ_natural_left_assoc, reassoc_of% hμ, tensorHom_comp_tensorHom]

/-- The identity, regrouped: the identity beside the rest. -/
theorem unzips_id (u : Relabel P (X ⊕ᵢ L)) (u' : Relabel (X ⊕ᵢ L) P) (h : ∀ j, u.f (u'.f j) = j) :
    Unzips (Converter.id P) (Converter.id X) L u u' :=
  Converter.q_eq_q.1 (by
    rw [Converter.q_comp, Converter.q_comp, Converter.q_id_parL, Category.id_comp, q_relay_comp,
      q_relay_eq_id h, Converter.q_id])

/-- The relays of a regrouping may be changed for ones moving every port alike. -/
theorem Unzips.congr {β : Converter P Q} {K : Converter X Y} {u u₂ : Relabel P (X ⊕ᵢ L)}
    {v v₂ : Relabel (Y ⊕ᵢ L) Q} (h : Unzips β K L u v) (hu : ∀ j, u₂.f j = u.f j)
    (hv : ∀ j, v₂.f j = v.f j) : Unzips β K L u₂ v₂ := by
  unfold Unzips at *
  refine h.trans (Converter.q_eq_q.1 ?_)
  rw [Converter.q_comp, Converter.q_comp, Converter.q_comp, Converter.q_comp, q_relay_congr hu,
    q_relay_congr hv]

variable {HU A Pr : Interface C}

/-- **A converter on part of each block, pulled out**: if `κ` is `K` beside `L`, then `κ` followed
by the regrouping `g'` is the regrouping `g` followed by `K` — reached through `k₁` and `k₂` — acting
on the honest ports `HU`, beside the rest `A`. `w` and `w'` match `A` with `L`, which may have
empty parts where `A` has none. -/
theorem Unzips.slide {κ : Converter Q Q'} {K : Converter X Y} {u : Relabel Q (X ⊕ᵢ L)}
    {v : Relabel (Y ⊕ᵢ L) Q'} (h : Unzips κ K L u v) (g : Relabel Q (HU ⊕ᵢ A))
    (g' : Relabel Q' (HU ⊕ᵢ (Pr ⊕ᵢ A))) (k₁ : Relabel HU X) (k₂ : Relabel Y (HU ⊕ᵢ Pr))
    (w : Relabel A L) (w' : Relabel L A) (hw : ∀ j, w.f (w'.f j) = j)
    (hu : ∀ j, u.f j = (g.comp (k₁.sum w)).f j)
    (hv : ∀ j, (v.comp g').f j = ((k₂.sum w').comp (Relabel.assoc HU Pr A)).f j) :
    κ.comp (Converter.relay g') ≈
      (Converter.relay g).comp (((Converter.relay k₁).comp (K.comp (Converter.relay k₂))).act A) := by
  refine Converter.q_eq_q.1 ?_
  have hA : K.q ▷ A.q = (X.q ◁ (Converter.relay w).q) ≫ (K.q ▷ L.q) ≫ (Y.q ◁ (Converter.relay w').q) := by
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, q_relay_comp,
      q_relay_eq_id hw, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [Converter.q_comp, Converter.q_eq_q.2 h]
  simp only [Converter.act, Converter.q_comp, Converter.q_parL, comp_whiskerRight, Category.assoc, hA]
  rw [q_relay_congr hu, ← q_relay_comp, q_relay_sum, tensorHom_def, q_relay_comp,
    q_relay_congr hv, ← q_relay_comp, q_relay_sum, tensorHom_def']
  simp only [Category.assoc]

/-- **Running side by side**: what runs side by side, each followed by something, is what runs side by
side, followed by those side by side. -/
theorem par_comp_equiv {S S' : Interface C} {α' : Converter P Q} {α : Converter P S} {κ : Converter S Q}
    {β' : Converter P' Q'} {β : Converter P' S'} {μ : Converter S' Q'} (h : α' ≈ α.comp κ)
    (h' : β' ≈ β.comp μ) : α'.par β' ≈ (α.par β).comp (κ.par μ) :=
  (Converter.Equiv.par h h').trans (Converter.interchange _ _ _ _)

/-- A converter, followed by nothing. -/
theorem equiv_comp_id (α : Converter P Q) : α ≈ α.comp (Converter.id Q) :=
  Converter.q_eq_q.1 (by simp)

end ACLang
