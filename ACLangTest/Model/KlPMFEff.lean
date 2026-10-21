/-
# Test fixture: classical code in the classical model is a `PMF` computation

In the classical model a classical handler is exactly the `PMF` computation its code describes:
`kernel_res_step`, proved once by induction on the code. A proof about a classical specification
therefore never unfolds generated morphisms; it rewrites with this and reasons about Lean functions.
(This belongs to ac-classical; it is here so that ac-lang's tests and benchmarks have it.)
-/
import ACLangTest.Model.KlPMF
import ACLang.Target.Eff.Basic

open CategoryTheory MonoidalCategory AC ACLang

noncomputable section

namespace ACLangTest.KlPMF

/-- The values of a list of register types, as an element of the state they make up. In the classical
model the two are the same nested tuple; this is the identity, written by recursion so that it
computes on every concrete list. -/
def ev : (Ts : List (RegTy KlPMF)) → Vals Ts → (ctx (regs Ts) : KlPMF)
  | [], _ => PUnit.unit
  | _ :: Ts, p => ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF))

@[simp] theorem ev_nil (v : Vals ([] : List (RegTy KlPMF))) : ev [] v = PUnit.unit := rfl
@[simp] theorem ev_cons (T : RegTy KlPMF) (Ts : List (RegTy KlPMF)) (p : Vals (T :: Ts)) :
    ev (T :: Ts) p = ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF)) := rfl

/-- The model's uniform draw is the uniform distribution. -/
@[simp] theorem kernel_unif (X : Type) [Fintype X] [Nonempty X] [CanHold KlPMF X] (u : PUnit) :
    kernel (@Uniform.unif KlPMF _ _ _ _ X _ _ _ (CanHold.uniform X)) u = PMF.uniformOfFintype X :=
  rfl

/-- Classical code that asks nothing, as the `PMF` computation it is: a draw is the uniform
distribution. -/
def toPMF {α : Type} : Eff (CIface.empty (C := KlPMF)) α → PMF α
  | .pure a => PMF.pure a
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k => (PMF.uniformOfFintype X).bind fun x => toPMF (k x)
  | .ask i _ _ => i.elim

@[simp] theorem toPMF_pure {α : Type} (a : α) :
    toPMF (Eff.pure a : Eff (CIface.empty (C := KlPMF)) α) = PMF.pure a := rfl

@[simp] theorem toPMF_pure' {α : Type} (a : α) :
    toPMF (pure a : Eff (CIface.empty (C := KlPMF)) α) = PMF.pure a := rfl

@[simp] theorem toPMF_draw {α : Type} (X : Type) [Fintype X] [Nonempty X]
    (k : X → Eff (CIface.empty (C := KlPMF)) α) :
    toPMF (.draw X k) = (PMF.uniformOfFintype X).bind fun x => toPMF (k x) := rfl

@[simp] theorem toPMF_bind {α β : Type} (c : Eff (CIface.empty (C := KlPMF)) α)
    (f : α → Eff (CIface.empty (C := KlPMF)) β) : toPMF (c >>= f) = (toPMF c).bind fun a => toPMF (f a) := by
  induction c with
  | pure a => simp [PMF.pure_bind]
  | draw X k ih => simp only [Eff.draw_bind, toPMF_draw, ih, PMF.bind_bind]
  | ask i _ _ => exact i.elim

@[simp] theorem toPMF_map {α β : Type} (f : α → β) (c : Eff (CIface.empty (C := KlPMF)) α) :
    toPMF (f <$> c) = (toPMF c).map f := by
  rw [← bind_pure_comp, toPMF_bind]
  simp [PMF.map, Function.comp_def]

@[simp] theorem toPMF_uniform (X : Type) [Fintype X] [Nonempty X] :
    toPMF (Eff.uniform (I := CIface.empty) X) = PMF.uniformOfFintype X := by
  simp [Eff.uniform, PMF.bind_pure]

/-- Reading every register of the state, in the classical model: the branch for the values held. -/
theorem kernel_readVals {P : Interface KlPMF} [IsEmpty P.Port] {B : KlPMF} :
    (Ts : List (RegTy KlPMF)) → (k : Vals Ts → Prog P (𝟙_ KlPMF) B) → (v : Vals Ts) →
      kernel (readVals Ts k).close (ev Ts v) = kernel (k v).close PUnit.unit
  | [], k, ⟨⟩ => rfl
  | T :: Ts, k, (x, vs) => by
    simp only [readVals, Prog.close_case, register_case, kernel_caseK, ev_cons]
    simp [PMF.pure_bind, close_precomp, kernel_readVals Ts]

/-- Writing the registers of the state, in the classical model: the values, surely. -/
@[simp] theorem kernel_writeVals : (Ts : List (RegTy KlPMF)) → (v : Vals Ts) →
    kernel (writeVals Ts v) PUnit.unit = PMF.pure (ev Ts v)
  | [], ⟨⟩ => rfl
  | T :: Ts, (x, vs) => by
    simp [writeVals, kernel_writeVals Ts, PMF.pure_bind]

/-- **Compiled classical code, in the classical model, is the computation the code describes.** -/
theorem kernel_toProg {α : Type} {B : KlPMF}
    (c : Eff (CIface.empty (C := KlPMF)) α) (k : α → Prog (CIface.empty (C := KlPMF)).iface (𝟙_ KlPMF) B) :
    kernel (c.toProg (Γ := []) k).close PUnit.unit =
      (toPMF c).bind fun a => kernel (k a).close PUnit.unit := by
  induction c with
  | pure a => simp [PMF.pure_bind]
  | draw X c ih =>
    simp only [Eff.toProg, sampleAt, toPMF_draw]
    simp [close_precomp, intro, caseAt, split, join, appendIso, PMF.bind_bind, PMF.pure_bind, ih]
    rfl
  | ask i _ _ => exact i.elim

/-- **A classical resource's step, in the classical model**: run the handler's code on the question
and the state's values. -/
theorem kernel_res_step {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts)
    (j : O.Port) (q : O.Q j) (v : Vals Ts) :
    kernel ((CIface.Handler.res init h).step j) ((q, ev Ts v) : (_ ⊗ _ : KlPMF)) =
      (toPMF (h j q v)).bind fun p => PMF.pure ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF)) := by
  have := kernel_readVals (RegTy.of (O.Q j) :: Ts)
    (fun qv => (h j qv.1 qv.2).toProg (Γ := []) fun av =>
      .ret (writeVals (RegTy.of (O.A j) :: Ts) av)) (q, v)
  simp only [CIface.Handler.res, CIface.Handler.answer] at this ⊢
  rw [ev_cons] at this
  rw [this, kernel_toProg]
  simp

/-- **A classical resource's preparation, in the classical model.** -/
theorem kernel_res_init {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) :
    kernel (CIface.Handler.res init h).init PUnit.unit = (toPMF init).map (ev Ts) := by
  simp only [CIface.Handler.res]
  rw [kernel_toProg]
  simp [PMF.map, Function.comp_def]

end ACLangTest.KlPMF
