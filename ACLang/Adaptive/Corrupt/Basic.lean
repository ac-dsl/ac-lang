/-
# Corruptible parties pass corruptions on

An engine whose answers ask only inside, and which on corruption corrupts the resources below, passes
corruptions on and nothing else (`engine_transparent`): corrupting party `p`, it corrupts `p` below;
any other question corrupts nobody. That is what composing constructions against adaptive corruption
needs. Every corruptible party is such an engine (`corruptible_transparent`, `custom_transparent`).
-/
import ACLang.Adaptive.Corrupt.Defs

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C] {I O Adv : CIface C} {S : Type} [CanHold C S] [CanHold C (List (Event O))] {n : Nat}

/-- A port of the inside, not a corruption port below. -/
def IsInside {J : CIface C} : (I.sum J).Port → Prop
  | .inl _ => True
  | .inr _ => False

/-- **An engine passes corruptions on, and nothing else**, if its code asks only inside. -/
theorem engine_transparent {ι : Type} (p : ι)
    {ans : ∀ j, O.Q j → S → Eff (I.sum (CIface.corruptions n)) (O.A j × S)}
    {afterC : Option (∀ j, O.Q j → S → Eff (I.sum (CIface.corruptions n)) (O.A j × S))}
    {adv : ∀ a, Adv.Q a → S → Bool → List (Event O) → Eff (I.sum (CIface.corruptions n)) (Adv.A a × S)}
    (hans : ∀ j q v, (ans j q v).AsksOnly IsInside)
    (hafter : ∀ f ∈ afterC, ∀ j q v, (f j q v).AsksOnly IsInside)
    (hadv : ∀ a q v c hist, (adv a q v c hist).AsksOnly IsInside) (init : Eff (CIface.empty (C := C)) S) :
    ((engine ans afterC (corruptBelow I n) adv).conv (engineInit init)).Transparent
      (Sum.elim (fun _ => none) fun _ => some p)
      (Sum.elim (Sum.elim (fun _ => none) fun _ => some p) fun _ => none) := by
  have inside : ∀ {β : Type} {c : Eff (I.sum (CIface.corruptions n)) β} (L : Set ι),
      c.AsksOnly IsInside → c.AsksOnly fun i =>
        lab (P := (I.sum (CIface.corruptions n)).iface) (Sum.elim (fun _ => none) fun _ => some p) i ⊆ L :=
    fun _ h => Eff.AsksOnly.mono (fun | .inl _, _ => by simp [lab] | .inr _, h => h.elim) _ h
  refine CIface.Handler.conv_transparent (I := I.sum (CIface.corruptions n))
    (O := (O.sum CIface.corruption).sum Adv) _ _ _ ?_
  rintro ((j | ⟨⟩) | a) q ⟨v, c, hist, ⟨⟩⟩
  · simp only [engine]
    split
    · exact Eff.AsksOnly.bind (inside _ (hafter _ rfl j q v)) fun _ => trivial
    · exact Eff.AsksOnly.bind (inside _ (hans j q v)) fun _ => trivial
  · cases q
    refine Eff.AsksOnly.bind (Eff.asksOnly_forM _ fun _ => ⟨?_, fun _ => trivial⟩) fun _ => trivial
    simp [lab]
  · exact Eff.AsksOnly.bind (inside _ (hadv a q v c hist)) fun _ => trivial

variable {Ts : List (RegTy C)} [CanHold C (Vals Ts)]

/-- Code asking `I`, beside the corruption ports, asks only inside. -/
theorem asksOnly_inside {β : Type} (c : Eff I β) :
    (c.left (J := CIface.corruptions n)).AsksOnly IsInside :=
  Eff.asksOnly_left (C := C) (fun _ => trivial) c

/-- **A party's engine passes corruptions on, and nothing else.** -/
theorem corruptible_transparent {ι : Type} (p : ι) (active : Bool) (dflt : ∀ j, O.A j) (n : Nat)
    (h : CIface.Handler I O Ts) (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    ((h.corruptible active dflt n).conv (engineInit init)).Transparent
      (Sum.elim (fun _ => none) fun _ => some p)
      (Sum.elim (Sum.elim (fun _ => none) fun _ => some p) fun _ => none) := by
  refine engine_transparent p (fun _ _ _ => asksOnly_inside _) ?_ (fun _ _ _ _ _ => ?_) init
  · intro f hf
    cases active <;> simp [activeAns] at hf
    subst hf
    exact fun _ _ _ => trivial
  · trivial

/-- **A party corrupted in its own way passes corruptions on, and nothing else.** -/
theorem custom_transparent {ι : Type} (p : ι) (dA : ∀ a, Adv.A a) (n : Nat)
    (h hc : CIface.Handler I O Ts) (ha : CIface.Handler I Adv Ts)
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    ((CIface.Handler.custom dA n h hc ha).conv (engineInit init)).Transparent
      (Sum.elim (fun _ => none) fun _ => some p)
      (Sum.elim (Sum.elim (fun _ => none) fun _ => some p) fun _ => none) := by
  refine engine_transparent p (fun _ _ _ => asksOnly_inside _) ?_ ?_ init
  · rintro _ ⟨⟩ _ _ _
    exact asksOnly_inside _
  · intro _ _ _ c _
    cases c
    · trivial
    · exact asksOnly_inside _

end ACLang
