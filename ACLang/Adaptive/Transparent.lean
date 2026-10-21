/-
# Classical converters pass corruptions on

The core composes constructions against adaptive corruption only through protocols that are
**transparent** (`AC.Converter.Transparent`): answering a port, they corrupt below at most the party
that port corrupts. For a classical converter this is a property of its Lean code: what it asks.

`Eff.AsksOnly ok c` says the code `c` asks only at ports satisfying `ok`. A classical converter whose
code, answering each port `j`, asks only at ports corrupting no more than `j` does is transparent
(`CIface.Handler.conv_transparent`).
-/
import ACLang.Target.Eff.Defs
import AC.Security.Adaptive

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C] {I : CIface C} {α β : Type}

/-- The code asks only at ports satisfying `ok`. -/
def Eff.AsksOnly (ok : I.Port → Prop) : Eff I α → Prop
  | .pure _ => True
  | @Eff.draw _ _ _ _ _ _ _ _ _ _ _ _ k => ∀ x, AsksOnly ok (k x)
  | .ask i _ k => ok i ∧ ∀ a, AsksOnly ok (k a)

namespace Eff

variable {ok : I.Port → Prop}

@[simp] theorem asksOnly_pure (a : α) : (Pure.pure a : Eff I α).AsksOnly ok := trivial

@[simp] theorem asksOnly_query (i : I.Port) (q : I.Q i) : (Eff.query i q).AsksOnly ok ↔ ok i := by
  simp [Eff.query, AsksOnly]

theorem AsksOnly.bind {c : Eff I α} {f : α → Eff I β} (hc : c.AsksOnly ok)
    (hf : ∀ a, (f a).AsksOnly ok) : (c >>= f).AsksOnly ok := by
  induction c with
  | pure a => exact hf a
  | draw X k ih => exact fun x => ih x (hc x)
  | ask i q k ih => exact ⟨hc.1, fun a => ih a (hc.2 a)⟩

theorem AsksOnly.mono {ok ok' : I.Port → Prop} (h : ∀ i, ok i → ok' i) :
    (c : Eff I α) → c.AsksOnly ok → c.AsksOnly ok'
  | .pure _, _ => trivial
  | @Eff.draw _ _ _ _ _ _ _ _ _ _ _ _ k, hc => fun x => AsksOnly.mono h (k x) (hc x)
  | .ask _ _ k, hc => ⟨h _ hc.1, fun a => AsksOnly.mono h (k a) (hc.2 a)⟩

/-- Code asking only on the left asks only what is allowed there. -/
theorem asksOnly_left {J : CIface C} {ok : (I.sum J).Port → Prop} (h : ∀ i, ok (.inl i)) :
    (c : Eff I α) → (c.left (J := J)).AsksOnly ok
  | .pure _ => trivial
  | @Eff.draw _ _ _ _ _ _ _ _ _ _ _ _ k => fun x => asksOnly_left h (k x)
  | .ask i _ k => ⟨h i, fun a => asksOnly_left h (k a)⟩

theorem asksOnly_forM {γ : Type} (xs : List γ) {f : γ → Eff I PUnit} (hf : ∀ x, (f x).AsksOnly ok) :
    (xs.forM f).AsksOnly ok := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact AsksOnly.bind (hf x) fun _ => ih

end Eff

/-! ## Corruption patterns of compiled code -/

variable {ι : Type} {ℓ : I.iface.Port → Option ι} {L : Set ι}

theorem Eff.within_toProg {Γ : List C} {B : C} (c : Eff I α) {k : α → Prog I.iface (ctx Γ) B}
    {s : Set ι} (hs : s ⊆ L) (hc : c.AsksOnly fun i => lab ℓ i ⊆ L)
    (hk : ∀ a s', s' ⊆ L → (k a).Within ℓ (· ⊆ L) (· ⊆ L) s') :
    (c.toProg k).Within ℓ (· ⊆ L) (· ⊆ L) s := by
  induction c generalizing s with
  | pure a => exact hk a s hs
  | draw X c ih =>
    simp only [Eff.toProg, sampleAt, caseAt, Prog.within_precomp]
    exact fun x => (Prog.within_precomp _ _ _).2 (ih x hs (hc x))
  | ask i q c ih =>
    simp only [Eff.toProg, callAt, caseAt, Prog.within_precomp]
    have hs' : s ∪ lab ℓ i ⊆ L := Set.union_subset hs hc.1
    exact ⟨hs', (Prog.within_precomp _ _ _).2 fun a =>
      (Prog.within_precomp _ _ _).2 (ih a hs' (hc.2 a))⟩

theorem within_readVals {P : Interface C} {ℓP : P.Port → Option ι} {c l : Set ι → Prop} {B : C} :
    (Ts : List (RegTy C)) → {k : Vals Ts → Prog P (𝟙_ C) B} → {s : Set ι} →
      (∀ v, (k v).Within ℓP c l s) → (readVals Ts k).Within ℓP c l s
  | [], _, _, h => h ⟨⟩
  | _ :: Ts, _, _, h => fun x =>
    (Prog.within_precomp _ _ _).2 (within_readVals Ts fun vs => h (x, vs))

/-- **A classical converter is transparent** when, answering each port, its code asks only at ports
corrupting no more than that port does. -/
theorem CIface.Handler.conv_transparent {O : CIface C} {Ts : List (RegTy C)}
    (ℓO : O.iface.Port → Option ι) (h : CIface.Handler I O Ts)
    (init : Eff (CIface.empty (C := C)) (Vals Ts))
    (hh : ∀ j q v, (h j q v).AsksOnly fun i => lab ℓ i ⊆ lab ℓO j) :
    (h.conv init).Transparent ℓ ℓO := fun j =>
  within_readVals _ fun x => Eff.within_toProg _ (Set.empty_subset _) (hh j x.1 x.2)
    fun _ _ hs => hs

omit [SymmetricCategory C] [Model C] [Classical C] in
/-- The identity passes every corruption on as it is. -/
theorem transparent_id {P : Interface C} (ℓP : P.Port → Option ι) :
    (Converter.id P).Transparent ℓP ℓP := fun _ =>
  ⟨by simp, by simp [Prog.Within]⟩

omit [Classical C] in
/-- Converters side by side, each transparent, are transparent. -/
theorem transparent_par {P Q P' Q' : Interface C} {ℓP : P.Port → Option ι} {ℓQ : Q.Port → Option ι}
    {ℓP' : P'.Port → Option ι} {ℓQ' : Q'.Port → Option ι} {α : Converter P Q} {β : Converter P' Q'}
    (hα : α.Transparent ℓP ℓQ) (hβ : β.Transparent ℓP' ℓQ') :
    (α.par β).Transparent (Sum.elim ℓP ℓP') (Sum.elim ℓQ ℓQ') :=
  hα.parL.comp hβ.parR

end ACLang
