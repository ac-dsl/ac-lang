/-
# Counting queries: a cost model for every model

A distinguisher is a program, and a program's questions are nodes of it (`AC.Prog.call`), so how
many it asks can be counted in any model: `p.Asks n`, at most `n` on every path. **`queries`** is the
cost model whose budget is that count. A converter that asks at most `k` questions inside per
question it answers (`α.AsksPer k`) turns a distinguisher asking `q` into one asking `k * q`
(`overhead_asks`): its programs are substituted for the distinguisher's questions.

Relays, `id` and passing a port through ask one question per question; converters stacked multiply,
side by side take the larger (exactly: a question on one half is answered by that half alone); a world absorbed asks nothing of its own. A classical converter asks
what its code asks (`CIface.Handler.conv_asksPer`).

The count is of every question, at every port. Concrete bounds often count one kind — hash queries,
signing queries — apart; budgets per port are the refinement.
-/
import ACLang.Target.Cost.Defs
import ACLang.Target.Pow.Defs
import ACLang.Target.Sample
import ACLang.Target.Eff.Defs

universe v u

open CategoryTheory MonoidalCategory

namespace AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Prog

variable {P Q : Interface C}

/-- **`p` asks at most `n` questions**, on every path. -/
def Asks : {A B : C} → Prog P A B → ℕ → Prop
  | _, _, .ret _, _ => True
  | _, _, .call _ _ _ k, n => 0 < n ∧ k.Asks (n - 1)
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, n => ∀ x, (k x).Asks n

theorem Asks.mono : {A B : C} → (p : Prog P A B) → {n m : ℕ} → p.Asks n → n ≤ m → p.Asks m
  | _, _, .ret _, _, _, _, _ => trivial
  | _, _, .call _ _ _ k, _, _, h, hnm => ⟨Nat.lt_of_lt_of_le h.1 hnm, Asks.mono k h.2 (Nat.sub_le_sub_right hnm 1)⟩
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, _, _, h, hnm => fun x => Asks.mono (k x) (h x) hnm

@[simp] theorem asks_ret {A B : C} (f : A ⟶ B) (n : ℕ) : (ret f : Prog P A B).Asks n := trivial

@[simp] theorem asks_precomp {A' A B : C} (m : A' ⟶ A) (p : Prog P A B) (n : ℕ) :
    (p.precomp m).Asks n ↔ p.Asks n := by
  cases p <;> rfl

theorem Asks.comp {A B D : C} : (p : Prog P A B) → {q : Prog P B D} → {a b : ℕ} → p.Asks a →
    q.Asks b → (p.comp q).Asks (a + b)
  | .ret _, q, a, b, _, hq => (asks_precomp _ _ _).2 (Asks.mono q hq (Nat.le_add_left b a))
  | .call _ _ _ k, _, a, b, hp, hq =>
    ⟨Nat.lt_of_lt_of_le hp.1 (Nat.le_add_right a b),
      Asks.mono _ (Asks.comp k hp.2 hq) (by have := hp.1; omega)⟩
  | @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, _, _, _, hp, hq => fun x => Asks.comp (k x) (hp x) hq

@[simp] theorem asks_whiskerLeft (E : C) {A B : C} : (p : Prog P A B) → (n : ℕ) →
    ((p.whiskerLeft E).Asks n ↔ p.Asks n)
  | .ret _, _ => Iff.rfl
  | .call _ _ _ k, n => by
      simp only [whiskerLeft, Asks, asks_precomp, asks_whiskerLeft E k]
  | @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, n => by
      simp only [whiskerLeft, Asks, asks_precomp, asks_whiskerLeft E]

@[simp] theorem asks_embedL {P' : Interface C} {A B : C} : (p : Prog P A B) → (n : ℕ) →
    ((p.embedL (P' := P')).Asks n ↔ p.Asks n)
  | .ret _, _ => Iff.rfl
  | .call _ _ _ k, n => by simp only [embedL, Asks, asks_embedL k]
  | @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, n => by simp only [embedL, Asks, asks_embedL]

@[simp] theorem asks_embedR {P' : Interface C} {A B : C} : (p : Prog P' A B) → (n : ℕ) →
    ((p.embedR (P := P)).Asks n ↔ p.Asks n)
  | .ret _, _ => Iff.rfl
  | .call _ _ _ k, n => by simp only [embedR, Asks, asks_embedR k]
  | @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, n => by simp only [embedR, Asks, asks_embedR]

/-- A program over the empty interface asks nothing. -/
theorem asks_empty {A B : C} : (p : Prog (Interface.empty (C := C)) A B) → p.Asks 0
  | .ret _ => trivial
  | .call i _ _ _ => i.elim
  | @Prog.case _ _ _ _ _ _ _ _ _ _ _ k => fun x => asks_empty (k x)

/-- **Substitution multiplies**: a program asking `n` questions, each answered by a program asking
at most `k`, asks at most `k * n`. -/
theorem asks_subst {T : C} {σ : ∀ j, Prog P (Q.In j ⊗ T) (Q.Out j ⊗ T)} {k : ℕ}
    (hσ : ∀ j, (σ j).Asks k) : {A B : C} → (p : Prog Q A B) → {n : ℕ} → p.Asks n →
      (subst σ p).Asks (k * n)
  | _, _, .ret _, _, _ => trivial
  | _, _, .call j _ _ k', n, hp => by
      simp only [subst]
      refine Asks.mono _ (Asks.comp _ ((asks_precomp _ _ _).2 ((asks_whiskerLeft _ _ _).2 (hσ j)))
        ((asks_precomp _ _ _).2 (asks_subst hσ k' hp.2))) ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hp.1; omega⟩
      simp [Nat.mul_succ, Nat.add_comm]
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k', _, hp => fun x => (asks_precomp _ _ _).2 (asks_subst hσ (k' x) (hp x))

/-- **`p` only calls ports satisfying `S`.** -/
def CallsOnly (S : P.Port → Prop) : {A B : C} → Prog P A B → Prop
  | _, _, .ret _ => True
  | _, _, .call i _ _ k => S i ∧ k.CallsOnly S
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k => ∀ x, (k x).CallsOnly S

@[simp] theorem callsOnly_precomp (S : P.Port → Prop) {A' A B : C} (m : A' ⟶ A) (p : Prog P A B) :
    (p.precomp m).CallsOnly S ↔ p.CallsOnly S := by
  cases p <;> rfl

@[simp] theorem callsOnly_embedR {P' : Interface C} (S : (P' ⊕ᵢ P).Port → Prop) {A B : C} :
    (p : Prog P A B) → ((p.embedR (P := P')).CallsOnly S ↔ p.CallsOnly (fun i => S (.inr i)))
  | .ret _ => Iff.rfl
  | .call i _ _ k => by simp only [embedR, CallsOnly, callsOnly_embedR S k]
  | @Prog.case _ _ _ _ _ _ _ _ _ _ _ k => by simp only [embedR, CallsOnly, callsOnly_embedR S]

theorem callsOnly_of_forall (S : P.Port → Prop) (h : ∀ i, S i) : {A B : C} → (p : Prog P A B) → p.CallsOnly S
  | _, _, .ret _ => trivial
  | _, _, .call i _ _ k => ⟨h i, callsOnly_of_forall S h k⟩
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k => fun x => callsOnly_of_forall S h (k x)

/-- **Substitution, for a program that calls only some ports**: only those ports' answers need the
bound. -/
theorem asks_subst_on {T : C} {σ : ∀ j, Prog P (Q.In j ⊗ T) (Q.Out j ⊗ T)} {k : ℕ}
    {S : Q.Port → Prop} (hσ : ∀ j, S j → (σ j).Asks k) :
    {A B : C} → (p : Prog Q A B) → {n : ℕ} → p.CallsOnly S → p.Asks n → (subst σ p).Asks (k * n)
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .call j _ _ k', n, hS, hp => by
      simp only [subst]
      refine Asks.mono _ (Asks.comp _ ((asks_precomp _ _ _).2 ((asks_whiskerLeft _ _ _).2 (hσ j hS.1)))
        ((asks_precomp _ _ _).2 (asks_subst_on hσ k' hS.2 hp.2))) ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hp.1; omega⟩
      simp [Nat.mul_succ, Nat.add_comm]
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k', _, hS, hp =>
      fun x => (asks_precomp _ _ _).2 (asks_subst_on hσ (k' x) (hS x) (hp x))

end Prog

/-! ## Converters -/

namespace Converter

variable {P Q S P' Q' : Interface C}

/-- **`α` asks at most `k` questions inside**, answering any question outside. -/
def AsksPer (α : Converter P Q) (k : ℕ) : Prop := ∀ j, (α.answer j).Asks k

theorem AsksPer.mono {α : Converter P Q} {k m : ℕ} (h : α.AsksPer k) (hkm : k ≤ m) : α.AsksPer m :=
  fun j => (h j).mono _ hkm

theorem asksPer_id : (Converter.id P).AsksPer 1 := fun _ => ⟨by omega, trivial⟩

theorem asksPer_relay (m : Relabel P Q) : (Converter.relay m).AsksPer 1 :=
  fun _ => ⟨by omega, trivial⟩

theorem asksPer_comp {α : Converter P Q} {β : Converter Q S} {a b : ℕ} (hα : α.AsksPer a)
    (hβ : β.AsksPer b) : (α.comp β).AsksPer (a * b) := fun j =>
  Prog.Asks.mono _ (Prog.Asks.comp _ ((Prog.asks_precomp _ _ _).2 (Prog.asks_subst hα _ (hβ j)))
    (Prog.asks_ret _ 0)) (by simp)

theorem asksPer_parL [SymmetricCategory C] {α : Converter P Q} {k : ℕ} (hα : α.AsksPer k) :
    (α.parL P').AsksPer (max k 1)
  | .inl j => (Prog.asks_embedL _ _).2 ((hα j).mono _ (le_max_left _ _))
  | .inr _ => ⟨by omega, trivial⟩

theorem asksPer_parR [SymmetricCategory C] {β : Converter P' Q'} {k : ℕ} (hβ : β.AsksPer k) :
    (Converter.parR Q β).AsksPer (max k 1)
  | .inl _ => ⟨by omega, trivial⟩
  | .inr i => (Prog.asks_embedR _ _).2 ((hβ i).mono _ (le_max_left _ _))

/-- A system asks nothing: its programs are over the empty interface. -/
theorem asksPer_world (W : Converter Interface.empty P) : W.AsksPer 0 := fun _ => Prog.asks_empty _

/-- **Side by side asks the larger, not the product**: a question on the left half is answered by
`α` alone, one on the right by `β` alone; the other half only passes it. -/
theorem asksPer_par [SymmetricCategory C] {α : Converter P Q} {β : Converter P' Q'} {k l : ℕ}
    (hα : α.AsksPer k) (hβ : β.AsksPer l) : (α.par β).AsksPer (max k l)
  | Sum.inl j => by
      refine Prog.Asks.mono _ (Prog.Asks.comp _ ((Prog.asks_precomp _ _ _).2
        (Prog.asks_subst_on (S := fun j' => j' = Sum.inl j) (k := k) (n := 1) ?_ _ ?_ ?_)) (Prog.asks_ret _ 0)) ?_
      · rintro _ rfl; exact (Prog.asks_embedL _ _).2 (hα j)
      · exact ⟨rfl, trivial⟩
      · exact ⟨by omega, trivial⟩
      · simp
  | Sum.inr i => by
      refine Prog.Asks.mono _ (Prog.Asks.comp _ ((Prog.asks_precomp _ _ _).2
        (Prog.asks_subst_on (S := fun j' => ∃ i', j' = Sum.inr i') (k := 1) (n := l) ?_ _ ?_ ?_)) (Prog.asks_ret _ 0)) ?_
      · rintro _ ⟨i', rfl⟩; exact ⟨by omega, trivial⟩
      · exact (Prog.callsOnly_embedR _ _).2 (Prog.callsOnly_of_forall _ (fun _ => ⟨_, rfl⟩) _)
      · exact (Prog.asks_embedR _ _).2 (hβ i)
      · simp


section closed

variable [SymmetricCategory C] {H E H' E' : Interface C}

/-- **An absorbed world costs nothing**: questions to it are answered inside, the others pass. -/
theorem asksPer_absorbR (W' : Converter Interface.empty (H' ⊕ᵢ E')) : (W'.absorbR H E).AsksPer 1 :=
  ((asksPer_comp (asksPer_comp (asksPer_relay _) (asksPer_parR (asksPer_world W'))) (asksPer_relay _))).mono
    (by simp)

theorem asksPer_absorbL (W : Converter Interface.empty (H ⊕ᵢ E)) : (W.absorbL H' E').AsksPer 1 :=
  ((asksPer_comp (asksPer_comp (asksPer_relay _) (asksPer_parL (asksPer_world W))) (asksPer_relay _))).mono
    (by simp)

theorem asksPer_act {HT HU A : Interface C} {ρ : Converter HT (HU ⊕ᵢ A)} {k : ℕ} (hρ : ρ.AsksPer k) :
    (ρ.act E).AsksPer (max k 1) :=
  (asksPer_comp (asksPer_parL hρ) (asksPer_relay _)).mono (by simp)

end closed

end Converter

end AC

namespace ACLang

open AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {P Q : Interface C}

/-! ## Classical code -/

section classical

variable [Classical C]

namespace Eff

variable {I : CIface C} {α : Type}

/-- **The code asks at most `n` questions**, on every path. -/
def Asks : Eff I α → ℕ → Prop
  | .pure _, _ => True
  | @Eff.draw _ _ _ _ _ _ _ _ _ _ _ _ k, n => ∀ x, Asks (k x) n
  | .ask _ _ k, n => 0 < n ∧ ∀ a, Asks (k a) (n - 1)

@[simp] theorem asks_pure' (a : α) (n : ℕ) : (Pure.pure a : Eff I α).Asks n := trivial
@[simp] theorem asks_draw (X : Type) [Fintype X] [Nonempty X] [CanHold C X] (k : X → Eff I α)
    (n : ℕ) : (Eff.draw X k).Asks n ↔ ∀ x, (k x).Asks n := Iff.rfl
@[simp] theorem asks_ask (i : I.Port) (q : I.Q i) (k : I.A i → Eff I α) (n : ℕ) :
    (Eff.ask i q k).Asks n ↔ 0 < n ∧ ∀ a, (k a).Asks (n - 1) := Iff.rfl
@[simp] theorem query_def (i : I.Port) (q : I.Q i) : Eff.query i q = Eff.ask i q Eff.pure := rfl
@[simp] theorem asks_ite (c : Prop) [Decidable c] (a b : Eff I α) (n : ℕ) :
    (if c then a else b).Asks n ↔ (c → a.Asks n) ∧ (¬c → b.Asks n) := by
  by_cases h : c <;> simp [h]

@[simp] theorem asks_map {β : Type} (f : α → β) : (c : Eff I α) → (n : ℕ) → ((f <$> c).Asks n ↔ c.Asks n)
  | .pure _, _ => Iff.rfl
  | @Eff.draw _ _ _ _ _ _ _ _ _ _ _ _ k, n => forall_congr' fun x => asks_map f (k x) n
  | .ask _ _ k, n => and_congr_right fun _ => forall_congr' fun a => asks_map f (k a) (n - 1)

theorem Asks.mono : (c : Eff I α) → {n m : ℕ} → c.Asks n → n ≤ m → c.Asks m
  | .pure _, _, _, _, _ => trivial
  | @Eff.draw _ _ _ _ _ _ _ _ _ _ _ _ k, _, _, h, hnm => fun x => Asks.mono (k x) (h x) hnm
  | .ask _ _ k, _, _, h, hnm =>
    ⟨Nat.lt_of_lt_of_le h.1 hnm, fun a => Asks.mono (k a) (h.2 a) (Nat.sub_le_sub_right hnm 1)⟩

/-- **Compiled code asks what the code asks**, then what the continuation does. -/
theorem asks_toProg {Γ : List C} {B : C} : (c : Eff I α) → {k : α → Prog I.iface (ctx Γ) B} →
    {n m : ℕ} → c.Asks n → (∀ a, (k a).Asks m) → (c.toProg k).Asks (n + m)
  | .pure a, _, n, m, _, hk => (hk a).mono _ (Nat.le_add_left m n)
  | @Eff.draw _ _ _ _ _ _ _ _ _ _ _ _ c, _, _, _, hc, hk => by
    simp only [toProg, sampleAt, caseAt, Prog.asks_precomp]
    exact fun x => (Prog.asks_precomp _ _ _).2 (asks_toProg (c x) (hc x) hk)
  | .ask i q c, _, n, m, hc, hk => by
    simp only [toProg, callAt, caseAt, Prog.asks_precomp]
    refine ⟨Nat.lt_of_lt_of_le hc.1 (Nat.le_add_right n m), (Prog.asks_precomp _ _ _).2 fun a => ?_⟩
    exact (Prog.asks_precomp _ _ _).2 ((asks_toProg (c a) (hc.2 a) hk).mono _ (by have := hc.1; omega))

end Eff

theorem asks_readVals {P : Interface C} {B : C} {n : ℕ} :
    (Ts : List (RegTy C)) → {k : Vals Ts → Prog P (𝟙_ C) B} → (∀ v, (k v).Asks n) →
      (readVals Ts k).Asks n
  | [], _, h => h ⟨⟩
  | _ :: Ts, _, h => fun x => (Prog.asks_precomp _ _ _).2 (asks_readVals Ts fun vs => h (x, vs))

/-- **A handler's code asks at most `k` questions**, at every port, question and state. A predicate,
not a `∀`, so that a certificate of it is found as one fact (`#strength`). -/
def CIface.Handler.AsksPer {I O : CIface C} {Ts : List (RegTy C)} (h : CIface.Handler I O Ts)
    (k : ℕ) : Prop :=
  ∀ j q v, (h j q v).Asks k

/-- **A classical converter asks what its code asks**, answering each port. -/
theorem CIface.Handler.conv_asksPer {I O : CIface C} {Ts : List (RegTy C)} {k : ℕ}
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler I O Ts)
    (hh : h.AsksPer k) : (h.conv init).AsksPer k := fun j =>
  asks_readVals _ fun x => by
    simpa using Eff.asks_toProg (m := 0) (h j x.1 x.2) (hh j x.1 x.2) fun _ => Prog.asks_ret _ 0

end classical

/-- **The queries cost model**: a distinguisher within `q` asks at most `q` questions. -/
abbrev queries : CostModel C where
  Budget := ℕ
  Within D q := (D.answer ()).Asks q
  mono h hD := hD.mono _ h

/-- **Absorbing `α`, asking `k` per question, multiplies the queries by `k`.** -/
theorem overhead_asks {α : Converter P Q} {k : ℕ} (hα : α.AsksPer k) :
    Overhead queries α fun (q : ℕ) => k * q := fun D q hD =>
  Prog.Asks.mono _ (Prog.Asks.comp _ ((Prog.asks_precomp _ _ _).2 (Prog.asks_subst hα _ hD))
    (Prog.asks_ret _ 0)) (by simp)

end ACLang
