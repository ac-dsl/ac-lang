-- C1 spike (2026-11-02): per-port query counts over any model, compiled against ac-lang. Not part of any library.
-- Proved: AsksAt, comp, substitution by a matrix (asksAt_subst), id, relay, comp, exact parL/parR. See plans/c1-per-port-budgets.md.
import ACLang.Target.Cost.Queries
open CategoryTheory MonoidalCategory
universe v u
noncomputable section
namespace AC
open scoped Classical
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Prog
variable {P Q : Interface C}

/-- Spend one question at port `i`. -/
def spend (b : P.Port → ℕ) (i : P.Port) : P.Port → ℕ := fun j => if j = i then b j - 1 else b j

/-- **`p` asks at most `b i` questions at each port `i`**, on every path. -/
def AsksAt : {A B : C} → Prog P A B → (P.Port → ℕ) → Prop
  | _, _, .ret _, _ => True
  | _, _, .call i _ _ k, b => 0 < b i ∧ k.AsksAt (spend b i)
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, b => ∀ x, (k x).AsksAt b

theorem AsksAt.mono : {A B : C} → (p : Prog P A B) → {b b' : P.Port → ℕ} → p.AsksAt b → (∀ i, b i ≤ b' i) → p.AsksAt b'
  | _, _, .ret _, _, _, _, _ => trivial
  | _, _, .call i _ _ k, b, b', h, hb =>
    ⟨Nat.lt_of_lt_of_le h.1 (hb i), AsksAt.mono k h.2 fun j => by
      unfold spend; split <;> [exact Nat.sub_le_sub_right (hb j) 1; exact hb j]⟩
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, _, _, h, hb => fun x => AsksAt.mono (k x) (h x) hb


@[simp] theorem asksAt_ret {A B : C} (f : A ⟶ B) (b : P.Port → ℕ) : (ret f : Prog P A B).AsksAt b := trivial

@[simp] theorem asksAt_precomp {A' A B : C} (m : A' ⟶ A) (p : Prog P A B) (b : P.Port → ℕ) :
    (p.precomp m).AsksAt b ↔ p.AsksAt b := by
  cases p <;> rfl

theorem spend_add_le (a c : P.Port → ℕ) (i : P.Port) (h : 0 < a i) (j : P.Port) :
    spend a i j + c j ≤ spend (fun j => a j + c j) i j := by
  by_cases hj : j = i
  · subst hj; simp only [spend, if_true]; omega
  · simp [spend, hj]

theorem AsksAt.comp {A B D : C} : (p : Prog P A B) → {q : Prog P B D} → {a c : P.Port → ℕ} →
    p.AsksAt a → q.AsksAt c → (p.comp q).AsksAt (fun j => a j + c j)
  | .ret _, q, a, c, _, hq => (asksAt_precomp _ _ _).2 (AsksAt.mono q hq fun j => Nat.le_add_left _ _)
  | .call i _ _ k, _, a, c, hp, hq =>
    ⟨Nat.lt_of_lt_of_le hp.1 (Nat.le_add_right _ _),
      AsksAt.mono _ (AsksAt.comp k hp.2 hq) (spend_add_le a c i hp.1)⟩
  | @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, _, _, _, hp, hq => fun x => AsksAt.comp (k x) (hp x) hq

@[simp] theorem asksAt_whiskerLeft (E : C) {A B : C} : (p : Prog P A B) → (b : P.Port → ℕ) →
    ((p.whiskerLeft E).AsksAt b ↔ p.AsksAt b)
  | .ret _, _ => Iff.rfl
  | .call _ _ _ k, b => by
      simp only [whiskerLeft, AsksAt, asksAt_precomp, asksAt_whiskerLeft E k]
  | @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, b => by
      simp only [whiskerLeft, AsksAt, asksAt_precomp, asksAt_whiskerLeft E]

/-- **The matrix acts**: a program asking `b j` at each port `j` of `Q`, each question answered by a
program asking `M j i` at port `i` of `P`, asks `∑ j, b j * M j i` at `i`. -/
def act [Fintype Q.Port] (M : Q.Port → P.Port → ℕ) (b : Q.Port → ℕ) : P.Port → ℕ :=
  fun i => ∑ j, b j * M j i

theorem act_spend [Fintype Q.Port] (M : Q.Port → P.Port → ℕ) (b : Q.Port → ℕ) (j : Q.Port) (h : 0 < b j)
    (i : P.Port) : M j i + act M (spend b j) i = act M b i := by
  unfold act spend
  have : ∀ j', b j' * M j' i = (if j' = j then b j' - 1 else b j') * M j' i + if j' = j then M j' i else 0 := by
    intro j'; by_cases hj : j' = j
    · subst hj; simp; obtain ⟨n, hn⟩ : ∃ n, b j' = n + 1 := ⟨b j' - 1, by omega⟩; simp [hn, Nat.add_mul]
    · simp [hj]
  rw [Finset.sum_congr rfl fun j' _ => this j', Finset.sum_add_distrib]
  simp [add_comm]


/-- **Substitution acts by the matrix**: a program asking `b j` at each port `j` of `Q`, each question
answered by a program asking `M j i` at `i`, asks `∑ j, b j * M j i` at port `i`. -/
theorem asksAt_subst [Fintype Q.Port] {T : C} {σ : ∀ j, Prog P (Q.In j ⊗ T) (Q.Out j ⊗ T)}
    {M : Q.Port → P.Port → ℕ} (hσ : ∀ j, (σ j).AsksAt (M j)) :
    {A B : C} → (p : Prog Q A B) → {b : Q.Port → ℕ} → p.AsksAt b → (subst σ p).AsksAt (act M b)
  | _, _, .ret _, _, _ => trivial
  | _, _, .call j _ _ k', b, hp => by
      simp only [subst]
      refine AsksAt.mono _ (AsksAt.comp _ ((asksAt_precomp _ _ _).2 ((asksAt_whiskerLeft _ _ _).2 (hσ j)))
        ((asksAt_precomp _ _ _).2 (asksAt_subst hσ k' hp.2))) fun i => ?_
      exact (act_spend M b j hp.1 i).le
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k', _, hp =>
      fun x => (asksAt_precomp _ _ _).2 (asksAt_subst hσ (k' x) (hp x))


/-- The unit matrix: one question at one port. -/
def one [DecidableEq P.Port] (i : P.Port) : P.Port → ℕ := fun j => if j = i then 1 else 0

theorem asksAt_embedL {P' : Interface C} {A B : C} : (p : Prog P A B) → (b : (P ⊕ᵢ P').Port → ℕ) →
    ((p.embedL (P' := P')).AsksAt b ↔ p.AsksAt (fun i => b (.inl i)))
  | .ret _, _ => Iff.rfl
  | .call i _ _ k, b => by
      simp only [embedL, AsksAt]
      refine and_congr (by simp) ?_
      rw [asksAt_embedL k (spend b (.inl i))]
      refine iff_of_eq (congrArg _ (funext fun j => ?_))
      simp [spend]
  | @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, b => by
      simp only [embedL, AsksAt, asksAt_embedL]

theorem asksAt_embedR {P' : Interface C} {A B : C} : (p : Prog P' A B) → (b : (P ⊕ᵢ P').Port → ℕ) →
    ((p.embedR (P := P)).AsksAt b ↔ p.AsksAt (fun i => b (.inr i)))
  | .ret _, _ => Iff.rfl
  | .call i _ _ k, b => by
      simp only [embedR, AsksAt]
      refine and_congr (by simp) ?_
      rw [asksAt_embedR k (spend b (.inr i))]
      refine iff_of_eq (congrArg _ (funext fun j => ?_))
      simp [spend]
  | @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, b => by
      simp only [embedR, AsksAt, asksAt_embedR]

end Prog

namespace Converter
variable {P Q S P' Q' : Interface C}

/-- **`α` asks `M j i` questions at port `i` inside** to answer a question at port `j` outside. -/
def AsksMat (α : Converter P Q) (M : Q.Port → P.Port → ℕ) : Prop := ∀ j, (α.answer j).AsksAt (M j)

theorem asksMat_id : (Converter.id P).AsksMat fun j => Prog.one j := fun j =>
  ⟨by simp [Prog.one], trivial⟩

theorem asksMat_relay (m : Relabel P Q) : (Converter.relay m).AsksMat fun j => Prog.one (m.f j) :=
  fun j => ⟨by simp [Prog.one], trivial⟩

theorem asksMat_comp [Fintype Q.Port] {α : Converter P Q} {β : Converter Q S} {Ma Mb}
    (hα : α.AsksMat Ma) (hβ : β.AsksMat Mb) :
    (α.comp β).AsksMat fun k i => ∑ q, Mb k q * Ma q i := fun k =>
  Prog.AsksAt.mono _ (Prog.AsksAt.comp _ ((Prog.asksAt_precomp _ _ _).2 (Prog.asksAt_subst hα _ (hβ k)))
    (Prog.asksAt_ret _ 0)) (by intro i; simp [Prog.act])



section braided
variable [SymmetricCategory C]

/-- **Side by side is exact**: `α` on the left half asks what `α` asks there, and each question on the
right half passes as one. No `max`: the matrix is block-diagonal. -/
theorem asksMat_parL {α : Converter P Q} {M} (h : α.AsksMat M) :
    (α.parL P').AsksMat (Sum.elim (fun j => Sum.elim (M j) 0) (fun i => Prog.one (.inr i))) := by
  rintro (j | i)
  · exact (Prog.asksAt_embedL _ _).2 (by simpa using h j)
  · exact ⟨by simp [Prog.one], trivial⟩

theorem asksMat_parR {β : Converter P' Q'} {M} (h : β.AsksMat M) :
    (Converter.parR Q β).AsksMat (Sum.elim (fun j => Prog.one (.inl j)) (fun i => Sum.elim 0 (M i))) := by
  rintro (j | i)
  · exact ⟨by simp [Prog.one], trivial⟩
  · exact (Prog.asksAt_embedR _ _).2 (by simpa using h i)

end braided

end Converter
end AC
