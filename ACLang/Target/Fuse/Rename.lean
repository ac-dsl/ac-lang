/-
# Relays, absorbed into classical code

A relay below a classical converter renames the questions it asks; above, the ports it answers. Both
are Lean functions of the code (`Eff.mapAsks`, `CIface.Handler.mapPorts`), along a classical
relabelling: where each port goes, with its question and answer types the same.
-/
import ACLang.Target.Simulate.Basic

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- Registers for equal types are the same object. -/
theorem reg_congr {X Y : Type} [CanHold C X] [CanHold C Y] (e : X = Y) : reg C X = reg C Y := by
  subst e; rfl

/-- A **classical relabelling**: where each port of `M` is realised in `N`, with the same types. -/
structure CRelabel (N M : CIface C) where
  /-- The port of `N` realising each port of `M`. -/
  f : M.Port → N.Port
  hQ : ∀ i, N.Q (f i) = M.Q i
  hA : ∀ i, N.A (f i) = M.A i

variable {N M O : CIface C}

/-- The relabelling of the core it stands for. -/
@[reducible] def CRelabel.toRelabel (r : CRelabel N M) : Relabel N.iface M.iface where
  f := r.f
  hIn i := reg_congr (r.hQ i).symm
  hOut i := reg_congr (r.hA i).symm

/-- **Code asking `M`, as code asking `N`**: each question at the port realising it. -/
def Eff.mapAsks (r : CRelabel N M) {α : Type} : Eff M α → Eff N α
  | .pure a => .pure a
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k => .draw X fun x => mapAsks r (k x)
  | .ask i q k => .ask (r.f i) (cast (r.hQ i).symm q) fun a => mapAsks r (k (cast (r.hA i) a))

open Lean Meta in
/-- A cast between definitionally equal types is its argument: what renaming leaves in a fused
handler's code, once its ports are known. Sound by `Eq`'s K-like reduction; not a default `simp`
lemma, since it unfolds types at default transparency. -/
dsimproc_decl castDefeq (cast _ _) := fun e => do
  let_expr cast A B _ a := e | return .continue
  if ← withDefault (isDefEq A B) then return .visit a else return .continue

@[simp] theorem Eff.mapAsks_pure (r : CRelabel N M) {α : Type} (a : α) :
    (Pure.pure a : Eff M α).mapAsks r = Pure.pure a := rfl

@[simp] theorem Eff.mapAsks_bind (r : CRelabel N M) {α β : Type} (c : Eff M α) (g : α → Eff M β) :
    (c >>= g).mapAsks r = c.mapAsks r >>= fun a => (g a).mapAsks r := by
  induction c with
  | pure a => rfl
  | draw X k ih => exact congrArg (Eff.draw X) (funext ih)
  | ask i q k ih => exact congrArg (Eff.ask _ _) (funext fun a => ih _)

@[simp] theorem Eff.mapAsks_map (r : CRelabel N M) {α β : Type} (f : α → β) (c : Eff M α) :
    (f <$> c).mapAsks r = f <$> c.mapAsks r := by
  simp only [← bind_pure_comp, Eff.mapAsks_bind]; rfl

/-- A question asked through a relabelling with equal types is the question at the port realising it,
its payload and answer cast. -/
theorem ask_cast {X Y U V : Type} [CanHold C X] [CanHold C Y] [CanHold C U] [CanHold C V]
    (e : Y = X) (e' : V = U) {S D : C} (Γ : List C) (q : X) (st : reg C Y ⊗ S ⟶ reg C V ⊗ S)
    (g : U → (ctx ([] : List C) ⊗ (ctx Γ ⊗ S) ⟶ D)) :
    (intro [] Γ (Register.point (C := C) q) ▷ S) ≫ ((β_ (reg C X) (ctx Γ)).hom ▷ S) ≫
      (α_ (ctx Γ) (reg C X) S).hom ≫
      (ctx Γ ◁ ((eqToHom (reg_congr e.symm) ▷ S) ≫ st ≫ (eqToHom (reg_congr e'.symm).symm ▷ S))) ≫
      (α_ (ctx Γ) (reg C U) S).inv ≫ ((β_ (ctx Γ) (reg C U)).hom ▷ S) ≫
      Register.case (((split [] (reg C U) Γ).hom ▷ S) ≫ (α_ (ctx []) (reg C U ⊗ ctx Γ) S).hom ≫
        (ctx [] ◁ (α_ (reg C U) (ctx Γ) S).hom)) g =
    (intro [] Γ (Register.point (C := C) (cast e.symm q)) ▷ S) ≫ ((β_ (reg C Y) (ctx Γ)).hom ▷ S) ≫
      (α_ (ctx Γ) (reg C Y) S).hom ≫ (ctx Γ ◁ st) ≫
      (α_ (ctx Γ) (reg C V) S).inv ≫ ((β_ (ctx Γ) (reg C V)).hom ▷ S) ≫
      Register.case (((split [] (reg C V) Γ).hom ▷ S) ≫ (α_ (ctx []) (reg C V ⊗ ctx Γ) S).hom ≫
        (ctx [] ◁ (α_ (reg C V) (ctx Γ) S).hom)) (fun x => g (cast e' x)) := by
  subst e e'
  simp

theorem run_restrict_toProg (R : Resource N.iface) (r : CRelabel N M) {α : Type} {Γ : List C} {B : C}
    (c : Eff M α) (k : α → Prog M.iface (ctx Γ) B) :
    run (R.restrict r.toRelabel) (c.toProg k) =
      run R ((c.mapAsks r).toProg fun a => (k a).rename r.toRelabel) := by
  induction c with
  | pure a => exact (run_rename _ R (k a)).symm
  | draw X c ih =>
    simp only [Eff.toProg, Eff.mapAsks, sampleAt, run_precomp, run_caseAt, ih]
    rfl
  | ask i q c ih =>
    simp only [Eff.toProg, Eff.mapAsks, run_precomp, run_callAt, run_caseAt, ih, Resource.restrict_step,
      Resource.restrict_State]
    exact ask_cast (r.hQ i) (r.hA i) Γ q (R.step (r.f i)) _

/-- Reading the state, through a relabelling of what the rest asks. -/
theorem run_restrict_readVals (R : Resource N.iface) (m : Relabel N.iface M.iface) {B : C} :
    (Ts : List (RegTy C)) → (k : Vals Ts → Prog M.iface (𝟙_ C) B) →
      (k' : Vals Ts → Prog N.iface (𝟙_ C) B) → (∀ v, run (R.restrict m) (k v) = run R (k' v)) →
      run (R.restrict m) (readVals Ts k) = run R (readVals Ts k')
  | [], _, _, h => h ⟨⟩
  | _ :: Ts, k, k', h => by
    simp only [readVals, run, run_precomp, Resource.restrict_State]
    exact congrArg _ (funext fun x => by
      rw [run_restrict_readVals R m Ts _ _ fun vs => h (x, vs)])

/-- A handler asking `M`, as one asking `N`. -/
def CIface.Handler.mapAsks {Ts : List (RegTy C)} (r : CRelabel N M) (h : CIface.Handler M O Ts) :
    CIface.Handler N O Ts :=
  fun j q v => (h j q v).mapAsks r

/-- **A relay below a classical converter renames the questions it asks.** -/
theorem relay_comp_conv {Ts : List (RegTy C)} (r : CRelabel N M)
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler M O Ts) :
    (Converter.relay r.toRelabel).comp (h.conv init) ≈ (h.mapAsks r).conv init := by
  refine (relayCompHom _ _).equiv.trans (Converter.Hom.equiv
    { h := 𝟙 _
      init := Category.comp_id _
      answer := fun R j => ?_ })
  simp only [Converter.relabelIn, CIface.Handler.conv, run_rename, MonoidalCategory.whiskerLeft_id,
    id_whiskerRight, Category.id_comp, CIface.Handler.answer]
  erw [Category.comp_id]
  refine run_restrict_readVals R _ _ _ _ fun v => ?_
  rw [run_restrict_toProg]
  rfl

/-- A handler answering `O`, as one answering `O'`: each port as the port realising it does. -/
def CIface.Handler.mapPorts {I O' : CIface C} {Ts : List (RegTy C)} (r : CRelabel O O')
    (h : CIface.Handler I O Ts) : CIface.Handler I O' Ts :=
  fun j q v => (fun p => (cast (r.hA j) p.1, p.2)) <$> h (r.f j) (cast (r.hQ j).symm q) v

/-- Answering through a relabelling with equal types is answering the realising port, the question and
the answer cast. -/
theorem answer_cast {I : CIface C} {Ts : List (RegTy C)} {X Y U V : Type} [CanHold C X] [CanHold C Y]
    [CanHold C U] [CanHold C V] (e : X = Y) (e' : U = V) (R : Resource I.iface)
    (code : X → Vals Ts → Eff I (U × Vals Ts)) :
    run R (((readVals (RegTy.of X :: Ts) fun x => (code x.1 x.2).toProg (Γ := []) fun p =>
        .ret (writeVals (RegTy.of U :: Ts) p)).precomp (eqToHom (reg_congr e.symm) ▷ ctx (regs Ts))).comp
        (.ret (eqToHom (reg_congr e'.symm).symm ▷ ctx (regs Ts)))) =
      run R (readVals (RegTy.of Y :: Ts) fun y =>
        ((fun p => (cast e' p.1, p.2)) <$> code (cast e.symm y.1) y.2).toProg (Γ := []) fun p =>
          .ret (writeVals (RegTy.of V :: Ts) p)) := by
  subst e e'
  simp [run_comp, run_precomp]

/-- **A relay above a classical converter renames the ports it answers.** -/
theorem conv_comp_relay {I O' : CIface C} {Ts : List (RegTy C)} (r : CRelabel O O')
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler I O Ts) :
    (h.conv init).comp (Converter.relay r.toRelabel) ≈ (h.mapPorts r).conv init := by
  refine (compRelayHom _ _).equiv.trans (Converter.Hom.equiv
    { h := 𝟙 _
      init := Category.comp_id _
      answer := fun R j => ?_ })
  simp only [Converter.relabelOut, CIface.Handler.conv, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
    Category.id_comp, CIface.Handler.answer, CIface.Handler.mapPorts]
  erw [Category.comp_id]
  exact answer_cast (r.hQ j) (r.hA j) R (h (r.f j))

end ACLang
