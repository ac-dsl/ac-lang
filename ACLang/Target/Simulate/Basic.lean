/-
# Classical converters, simulated: the theorems

The core proves `≈` by simulations (`AC.Converter.Hom`): a map of states commuting with every answer.
For classical converters this file reduces such a proof to an equation between Lean code.

**A classical converter, against a composite** (`Simulation.equiv`). Let `h` be a classical
handler, and `h₁`, `h₂` two more, `h₂` sitting on `h₁`. Suppose a Lean function `f` maps `h`'s state
to the pair of `h₂`'s and `h₁`'s states, and running `h` then `f` is running `h₂` with `h₁`
substituted for its questions (`Eff.interp`). Then `h` is simulated by the stack of `h₁` and `h₂`,
so the two are contextually equivalent.

**The simulation.** Read `h`'s registers, and write `f` of their values into the stack's
registers. Only the register β-law is used: a register just written holding `x`, when read, gives
`x`. That is enough because every handler reads its whole state first and writes it whole at the
end. So whenever the stack's lower converter is asked a question, its registers hold values just
written.

**Beside ports passed on** (`SimulationBeside.equiv`): the same, when the upper handler answers
only some ports and the others pass straight to the lower one.

There is no η-law: reading a register and writing it back is a measurement, not the identity, in the
quantum model. That is why the simulation runs *from* the single converter *to* the stack, and not
the other way.
-/
import ACLang.Target.Eff.Basic

import ACLang.Target.Simulate.Defs
import ACLang.Target.Eff.Basic
import AC.System.Equiv

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [SymmetricCategory C] [Model C] [Classical C]

section interp

variable {I M : CIface C} {T : List (RegTy C)} {α β : Type} (h : CIface.Handler I M T)

@[simp] theorem Eff.interp_query (i : M.Port) (q : M.Q i) (s : Vals T) :
    (Eff.query i q).interp h s = h i q s := by
  simp only [Eff.query, Eff.interp]
  exact bind_pure _

@[simp] theorem Eff.interp_bind (c : Eff M α) (g : α → Eff M β) (s : Vals T) :
    (c >>= g).interp h s = c.interp h s >>= fun r => (g r.1).interp h r.2 := by
  induction c generalizing s with
  | pure a => rfl
  | draw X k ih => exact congrArg (Eff.draw X) (funext fun x => ih x s)
  | ask i q k ih => simp only [Eff.ask_bind, Eff.interp, bind_assoc, ih]

@[simp] theorem Eff.interp_map (f : α → β) (c : Eff M α) (s : Vals T) :
    (f <$> c).interp h s = (fun r => (f r.1, r.2)) <$> c.interp h s := by
  rw [map_eq_pure_bind, map_eq_pure_bind, Eff.interp_bind]
  rfl

end interp

/-! ## Running against a stack -/

section interp

variable {I M : CIface C} {T₁ : List (RegTy C)} (h₁ : CIface.Handler I M T₁)
  (i₁ : Eff (CIface.empty (C := C)) (Vals T₁)) (R : Resource I.iface)

/-- The lower converter's registers, written holding `w`, beside the resource's state `S`. -/
def put (S : C) (w : Vals T₁) : 𝟙_ C ⊗ S ⟶ 𝟙_ C ⊗ (ctx (regs T₁) ⊗ S) :=
  𝟙_ C ◁ ((λ_ S).inv ≫ (writeVals T₁ w ▷ S))

/-- Preparing something in front commutes with writing the lower converter's registers. -/
theorem put_intro (S : C) (w : Vals T₁) {A : C} (p : 𝟙_ C ⟶ A) :
    put S w ≫ (intro [] [] p ▷ _) ≫ ((split [] A []).hom ▷ _) ≫ (α_ _ _ _).hom ≫
        (ctx [] ◁ (α_ _ _ _).hom) =
      (intro [] [] p ▷ _) ≫ ((split [] A []).hom ▷ _) ≫ (α_ _ _ _).hom ≫ (ctx [] ◁ (α_ _ _ _).hom) ≫
        (ctx [] ◁ (A ◁ put S w)) := by
  simp only [put]
  rw [whisker_exchange_assoc]
  simp only [intro, split, join, appendIso, Iso.symm_hom, Iso.symm_inv]
  dsimp only [ctx_nil, ctx_cons, List.nil_append, List.cons_append]
  monoidal

/-- A question prepared in front, with the lower converter's registers written: the registers of the
lower handler's question and state, written. -/
theorem put_ask (S : C) (w : Vals T₁) {X : Type} [CanHold C X] (x : X) :
    put S w ≫ (intro [] [] (Register.point x) ▷ _) ≫ ((β_ (reg C X) (ctx [])).hom ▷ _) ≫
        (α_ _ _ _).hom ≫ (ctx [] ◁ (α_ (reg C X) _ S).inv) =
      ctx [] ◁ ((λ_ S).inv ≫ (writeVals (RegTy.of X :: T₁) (x, w) ▷ S)) := by
  simp only [put, intro, split, join, appendIso, Iso.symm_hom, Iso.symm_inv, writeVals,
    braiding_tensorUnit_right, tensorHom_def']
  dsimp only [ctx_nil, ctx_cons, List.nil_append, List.cons_append]
  monoidal

/-- The lower handler's answer and state, written: the answer prepared in front, with the lower
converter's registers written. -/
theorem put_answer (S : C) (w : Vals T₁) {X : Type} [CanHold C X] (x : X) :
    (writeVals (RegTy.of X :: T₁) (x, w) ▷ S) ≫ (λ_ _).inv ≫
        (ctx [] ◁ (α_ (reg C X) _ S).hom) ≫ (α_ (ctx []) (reg C X) _).inv ≫
        ((β_ (ctx []) (reg C X)).hom ▷ _) =
      put S w ≫ (intro [] [] (Register.point x) ▷ _) := by
  simp only [put, intro, split, join, appendIso, Iso.symm_hom, Iso.symm_inv, writeVals,
    braiding_tensorUnit_left, tensorHom_def']
  dsimp only [ctx_nil, ctx_cons, List.nil_append, List.cons_append]
  monoidal

omit [SymmetricCategory C] [Model C] [Classical C] in
theorem ctxNil_whiskerLeft {X Y : C} (f : X ⟶ Y) :
    ctx ([] : List C) ◁ f = (λ_ X).hom ≫ f ≫ (λ_ Y).inv :=
  id_whiskerLeft f

/-- **Running against a stack**, its lower converter's registers just written: running the code
with the lower handler substituted. -/
theorem run_attach_toProg {α : Type} {B : C} (c : Eff M α) (v : Vals T₁)
    {k : α → Prog M.iface (ctx []) B} {K : α × Vals T₁ → Prog I.iface (ctx []) (B ⊗ ctx (regs T₁))}
    (hk : ∀ a w, put R.State w ≫ run (attach (h₁.conv i₁) R) (k a) =
      run R (K (a, w)) ≫ (α_ _ _ _).hom) :
    put R.State v ≫ run (attach (h₁.conv i₁) R) (c.toProg k) =
      run R ((c.interp h₁ v).toProg K) ≫ (α_ _ _ _).hom := by
  induction c generalizing v with
  | pure a => exact hk a v
  | draw X c ih =>
    simp only [Eff.toProg, Eff.interp, sampleAt, run_precomp, run_caseAt, Category.assoc,
      Register.case_comp, Register.comp_case]
    rw [put_intro]
    simp only [← Category.assoc]
    rw [Register.case_right]
    congr 1
    funext x
    simp only [Category.assoc]
    rw [← ih x v]
    simp only [put, join, appendIso, Iso.symm_hom, Iso.symm_inv]
    dsimp only [ctx_nil, ctx_cons, List.nil_append, List.cons_append]
    monoidal
  | ask i q c ih =>
    simp only [Eff.toProg, Eff.interp, Eff.toProg_bind, run_precomp, run_callAt,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% put_ask, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
      CIface.Handler.answer, writeVals_run_readVals, ctxNil_whiskerLeft]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Iso.comp_inv_eq]
    simp only [Category.assoc]
    refine run_toProg_comp R _ fun ⟨b, w⟩ => ?_
    rw [run_ret, ← cancel_mono (α_ _ _ _).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← ih b w]
    rw [reassoc_of% put_answer]
    exact congrArg (put R.State w ≫ ·)
      (intro_run_caseAt (attach (h₁.conv i₁) R) [] [] b fun a => (c a).toProg k)

end interp

/-! ## A classical converter, against a stack -/

section stack

variable {I M O : CIface C} {Ts T₁ T₂ : List (RegTy C)}

/-- Running `h`, then the simulation: running `h`, writing `f` of its next state. -/
theorem run_answer_stackMap (R : Resource I.iface) (h : CIface.Handler I O Ts)
    (f : Vals Ts → Vals T₂ × Vals T₁) (j : O.Port) :
    run R (h.answer j) ≫ ((reg C (O.A j) ◁ stackMap f) ▷ R.State) =
      run R (readVals (RegTy.of (O.Q j) :: Ts) fun x =>
        (h j x.1 x.2).toProg (Γ := []) fun y => .ret (writeAnswer (y.1, f y.2))) := by
  refine run_readVals_comp R _ fun x => run_toProg_comp R _ fun y => ?_
  simp only [run_ret, ← comp_whiskerRight, writeVals, writeAnswer, stackMap, Category.assoc,
    tensorHom_def']
  rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc, writeVals_eval_readVals,
    Prog.eval_ret]

/-- Writing the stack's state is writing the lower handler's registers, then the upper one's. -/
theorem writePair_assoc (S : C) (v : Vals T₂ × Vals T₁) :
    (writePair v ▷ S) ≫ (α_ _ _ S).hom = put S v.2 ≫ (writeVals T₂ v.1 ▷ _) := by
  simp only [writePair, put, tensorHom_def']
  monoidal

/-- The upper handler's answer and state written, the lower one's beside: the answer and the stack's
state, written. -/
theorem put_ret (S : C) (w : Vals T₁) {X : Type} [CanHold C X] (a : X) (v₂ : Vals T₂) :
    put S w ≫ (writeVals (RegTy.of X :: T₂) (a, v₂) ▷ (ctx (regs T₁) ⊗ S)) =
      ((writeAnswer (a, (v₂, w)) ≫ (α_ _ _ _).inv) ▷ S) ≫ (α_ _ _ _).hom := by
  simp only [put, writeAnswer, writePair, writeVals, tensorHom_def']
  monoidal

omit [SymmetricCategory C] [Model C] [Classical C] in
/-- The state map, before reading the question: after it. -/
theorem stackMap_pre {Q Tso T₂o T₁o S : C} (m : Tso ⟶ T₂o ⊗ T₁o) :
    ((Q ◁ m) ▷ S) ≫ ((α_ Q T₂o T₁o).inv ▷ S) ≫ (α_ (Q ⊗ T₂o) T₁o S).hom ≫
        ((λ_ (Q ⊗ T₂o)).inv ▷ (T₁o ⊗ S)) ≫ (α_ (𝟙_ C) (Q ⊗ T₂o) (T₁o ⊗ S)).hom ≫
        (𝟙_ C ◁ (α_ Q T₂o (T₁o ⊗ S)).hom) =
      (((λ_ (Q ⊗ Tso)).inv ▷ S) ≫ (α_ (𝟙_ C) (Q ⊗ Tso) S).hom ≫ (𝟙_ C ◁ (α_ Q Tso S).hom)) ≫
        (𝟙_ C ◁ (Q ◁ ((m ▷ S) ≫ (α_ T₂o T₁o S).hom))) := by
  monoidal

omit [SymmetricCategory C] [Model C] [Classical C] in
theorem stackMap_branch {Tso T₂o T₁o S : C} (m : Tso ⟶ T₂o ⊗ T₁o) :
    (𝟙_ C ◁ ((m ▷ S) ≫ (α_ T₂o T₁o S).hom)) ≫ (α_ (𝟙_ C) T₂o (T₁o ⊗ S)).inv ≫
        ((λ_ T₂o).hom ▷ (T₁o ⊗ S)) =
      (α_ (𝟙_ C) Tso S).inv ≫ ((λ_ Tso).hom ▷ S) ≫ (m ▷ S) ≫ (α_ T₂o T₁o S).hom := by
  monoidal

/-- The simulation, then running the stack: running the upper handler with the lower one
substituted, from `f` of the state. -/
theorem stackMap_run_comp (R : Resource I.iface) (h₁ : CIface.Handler I M T₁)
    (i₁ : Eff (CIface.empty (C := C)) (Vals T₁)) (h₂ : CIface.Handler M O T₂)
    (i₂ : Eff (CIface.empty (C := C)) (Vals T₂)) (f : Vals Ts → Vals T₂ × Vals T₁) (j : O.Port) :
    ((reg C (O.Q j) ◁ stackMap f) ▷ R.State) ≫ run R (((h₁.conv i₁).comp (h₂.conv i₂)).answer j) =
      run R (readVals (RegTy.of (O.Q j) :: Ts) fun x =>
        ((h₂ j x.1 (f x.2).1).interp h₁ (f x.2).2).toProg (Γ := []) fun r =>
          .ret (writeAnswer (r.1.1, (r.1.2, r.2)))) := by
  rw [run_comp_answer]
  simp only [CIface.Handler.answer, readVals, run, run_precomp, Category.assoc, Register.comp_case,
    Register.case_comp]
  rw [stackMap_pre, Register.case_right]
  congr 1
  funext x
  rw [reassoc_of% stackMap_branch]
  congr 2
  rw [stackMap, ← run_readVals_ret R]
  refine run_readVals_comp R Ts fun v => ?_
  rw [run_ret, reassoc_of% writePair_assoc, writeVals_run_readVals_assoc (attach (h₁.conv i₁) R),
    ← Category.assoc,
    run_attach_toProg h₁ i₁ R _ _ (K := fun r => .ret (writeAnswer (r.1.1, (r.1.2, r.2)) ≫
      (α_ _ _ _).inv)) fun a w => by rw [run_ret, run_ret, put_ret]]
  simp only [Category.assoc]
  refine run_toProg_comp R _ fun r => ?_
  simp only [run_ret]
  monoidal

/-- Preparing `h`'s state, then the simulation: preparing the stack's, lower converter first. -/
theorem init_stackMap (init : Eff (CIface.empty (C := C)) (Vals Ts))
    (i₁ : Eff (CIface.empty (C := C)) (Vals T₁)) (i₂ : Eff (CIface.empty (C := C)) (Vals T₂))
    (f : Vals Ts → Vals T₂ × Vals T₁)
    (hinit : f <$> init = (do let v₁ ← i₁; let v₂ ← i₂; pure (v₂, v₁))) :
    (init.toProg (Γ := []) fun v => .ret (writeVals Ts v)).close ≫ stackMap f =
      (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (i₁.toProg (Γ := []) fun v => .ret (writeVals T₁ v)).close) ≫
        ((i₂.toProg (Γ := []) fun v => .ret (writeVals T₂ v)).close ▷ ctx (regs T₁)) := by
  rw [← leftUnitor_inv_naturality_assoc, close_toProg_comp (I := CIface.empty),
    close_toProg_comp (I := CIface.empty)]
  have e : (init.toProg fun v => (Prog.ret (writeVals Ts v)).comp (.ret (stackMap f))) =
      ((f <$> init).toProg (Γ := []) fun v => .ret (writePair v)) := by
    rw [Eff.toProg_map]
    congr 1
    funext v
    simp [Prog.comp, Prog.precomp, stackMap, writeVals_eval_readVals]
  rw [e, hinit]
  simp only [Eff.toProg_bind]
  refine close_toProg_congr (I := CIface.empty) (fun v₁ => ?_) i₁
  simp only [Prog.comp, Prog.precomp, Prog.close_ret]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange,
    show (λ_ (ctx ([] : List C))).inv = (ρ_ (𝟙_ C)).inv from unitors_inv_equal,
    ← rightUnitor_inv_naturality_assoc, close_toProg_comp (I := CIface.empty)]
  refine close_toProg_congr (I := CIface.empty) (fun v₂ => ?_) i₂
  simp [Prog.comp, Prog.precomp, writePair, tensorHom_def, unitors_inv_equal]
  rfl

variable {h : CIface.Handler I O Ts} {i₀ : Eff (CIface.empty (C := C)) (Vals Ts)}
  {h₁ : CIface.Handler I M T₁} {i₁ : Eff (CIface.empty (C := C)) (Vals T₁)}
  {h₂ : CIface.Handler M O T₂} {i₂ : Eff (CIface.empty (C := C)) (Vals T₂)}

/-- **A classical converter, simulated by a stack**: the simulation's map of states, written. -/
def Simulation.hom (s : Simulation h i₀ h₁ i₁ h₂ i₂) :
    Converter.Hom (h.conv i₀) ((h₁.conv i₁).comp (h₂.conv i₂)) where
  h := stackMap s.f
  init := init_stackMap i₀ i₁ i₂ s.f s.init
  answer R j := by
    refine (run_answer_stackMap R h s.f j).trans (Eq.trans ?_ (stackMap_run_comp R h₁ i₁ h₂ i₂ s.f j).symm)
    congr 2
    funext x
    have := congrArg (fun c => c.toProg (Γ := []) fun r => Prog.ret (writeAnswer r)) (s.step j x.1 x.2)
    simpa only [Eff.toProg_map] using this

/-- **A classical converter is equivalent to a stack** simulating it. -/
theorem Simulation.equiv (s : Simulation h i₀ h₁ i₁ h₂ i₂) :
    h.conv i₀ ≈ (h₁.conv i₁).comp (h₂.conv i₂) :=
  s.hom.equiv

end stack

/-! ## A classical converter, against a stack passing some ports on

The same, when the upper converter answers only some of the ports (`O`), and passes the others
(`A`) straight on to the lower one: `h` answers `A` as the lower handler does, leaving the upper
one's state alone. -/

section beside

variable {I M O A : CIface C} {Ts T₁ T₂ : List (RegTy C)}

/-- A converter on a sum, seen through its left ports: the converter of its left ports. -/
def restrictAttachIso (h₁ : CIface.Handler I (M.sum A) T₁) (i₁ : Eff (CIface.empty (C := C)) (Vals T₁))
    (R : Resource I.iface) :
    Resource.Iso ((attach (h₁.conv i₁) R).restrict (CIface.inlRelabel M A))
      (attach (h₁.restrictL.conv i₁) R) where
  e := Iso.refl _
  init := Category.comp_id _
  step j := by simp [attach]; rfl

/-- At a port the upper handler answers: the stack of the two handlers, the lower one seen through
those ports. -/
theorem beside_inl (h₁ : CIface.Handler I (M.sum A) T₁) (i₁ : Eff (CIface.empty (C := C)) (Vals T₁))
    (h₂ : CIface.Handler M O T₂) (i₂ : Eff (CIface.empty (C := C)) (Vals T₂)) (R : Resource I.iface)
    (j : O.Port) :
    run R (((h₁.conv i₁).comp (h₂.besideRaw A i₂)).answer (.inl j)) =
      run R (((h₁.restrictL.conv i₁).comp (h₂.conv i₂)).answer j) := by
  rw [run_comp_answer, run_comp_answer]
  simp only [CIface.Handler.besideRaw, run_rename]
  rw [run_iso' (restrictAttachIso h₁ i₁ R)]
  simp [restrictAttachIso]

/-- At a port passed on: the lower handler answers, the upper one's state, just written, waiting
beside. -/
theorem beside_inr (h : CIface.Handler I (O.sum A) Ts) (h₁ : CIface.Handler I (M.sum A) T₁)
    (i₁ : Eff (CIface.empty (C := C)) (Vals T₁))
    (h₂ : CIface.Handler M O T₂) (i₂ : Eff (CIface.empty (C := C)) (Vals T₂)) (R : Resource I.iface)
    (f : Vals Ts → Vals T₂ × Vals T₁) (a : A.Port)
    (hr : ∀ q v, (fun y => (y.1, f y.2)) <$> h (.inr a) q v =
      (fun r => (r.1, ((f v).1, r.2))) <$> h₁ (.inr a) q (f v).2) :
    run R (h.answer (.inr a)) ≫ ((reg C (A.A a) ◁ stackMap f) ▷ R.State) =
      ((reg C (A.Q a) ◁ stackMap f) ▷ R.State) ≫
        run R (((h₁.conv i₁).comp (h₂.besideRaw A i₂)).answer (.inr a)) := by
  have hK : ∀ x : Vals (RegTy.of (A.Q a) :: Ts),
      (h (.inr a) x.1 x.2).toProg (Γ := []) (fun y => Prog.ret (writeAnswer (y.1, f y.2))) =
        (h₁ (.inr a) x.1 (f x.2).2).toProg fun r => Prog.ret (writeAnswer (r.1, ((f x.2).1, r.2))) :=
    fun x => by
      have := congrArg (fun c => c.toProg (Γ := []) fun r => Prog.ret (writeAnswer r)) (hr x.1 x.2)
      simpa only [Eff.toProg_map] using this
  rw [run_answer_stackMap, run_comp_answer]
  simp only [CIface.Handler.besideRaw, run_pass, hK]
  -- the bystander: the upper converter's state, carried past, waits on the right
  rw [show ∀ {S' : C} (f' : reg C (A.Q a) ⊗ S' ⟶ reg C (A.A a) ⊗ S'),
      ((β_ (reg C (A.Q a)) (ctx (regs T₂))).hom ▷ S') ≫ (α_ _ _ _).hom ≫ (ctx (regs T₂) ◁ f') ≫
        (α_ _ _ _).inv ≫ ((β_ (reg C (A.A a)) (ctx (regs T₂))).inv ▷ S') =
      (α_ _ _ _).hom ≫ (reg C (A.Q a) ◁ (β_ S' (ctx (regs T₂))).inv) ≫ (α_ _ _ _).inv ≫
        (f' ▷ ctx (regs T₂)) ≫ (α_ _ _ _).hom ≫ (reg C (A.A a) ◁ (β_ S' (ctx (regs T₂))).hom) ≫
        (α_ _ _ _).inv from fun f' => by simp only [bystander_conj_assoc]; simp]
  simp only [CIface.Handler.answer, readVals, run, run_precomp, Register.case_whiskerRight,
    comp_whiskerRight, Category.assoc, Register.comp_case,
    Register.case_comp]
  -- the state map works on the right of the question, so it can be done in every branch
  conv_rhs =>
    enter [1]
    equals (((λ_ (ctx (regs (RegTy.of (A.Q a) :: Ts)))).inv ▷ R.State) ≫
        (α_ (𝟙_ C) (reg C (A.Q a) ⊗ ctx (regs Ts)) R.State).hom ≫
        (𝟙_ C ◁ (α_ (reg C (A.Q a)) (ctx (regs Ts)) R.State).hom)) ≫
        (𝟙_ C ◁ (reg C (A.Q a) ◁ ((stackMap f ▷ R.State) ≫ (α_ _ _ _).hom ≫
          (β_ (ctx (regs T₁) ⊗ R.State) (ctx (regs T₂))).inv))) =>
      monoidal
  rw [Register.case_right]
  congr 1
  funext x
  rw [id_whiskerLeft, reassoc_of% (show (α_ (𝟙_ C) (ctx (regs Ts)) R.State).inv ≫
    ((λ_ _).hom ▷ R.State) = (λ_ _).hom by monoidal)]
  simp only [Category.assoc]
  refine congrArg ((λ_ _).hom ≫ ·) ?_
  rw [stackMap, ← run_readVals_ret R]
  refine (run_readVals_comp R Ts fun v => ?_).symm
  simp only [run_ret]
  -- the upper state's registers, written, wait on the right while the lower handler runs
  have hpre : (writePair (f v) ▷ R.State) ≫ (α_ (ctx (regs T₂)) (ctx (regs T₁)) R.State).hom ≫
      (β_ (ctx (regs T₁) ⊗ R.State) (ctx (regs T₂))).inv ≫ (λ_ _).inv ≫ (α_ _ _ _).inv ≫
      ((α_ (𝟙_ C) (ctx (regs T₁)) R.State).inv ▷ ctx (regs T₂)) ≫
      ((λ_ (ctx (regs T₁))).hom ▷ R.State ▷ ctx (regs T₂)) =
      (ρ_ _).inv ≫ ((writeVals T₁ (f v).2 ▷ R.State) ⊗ₘ writeVals T₂ (f v).1) := by
    simp only [writePair, tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc (writeVals T₂ _ ▷ 𝟙_ C), ← whisker_exchange, comp_whiskerRight_assoc,
      associator_naturality_left_assoc, BraidedCategory.braiding_inv_naturality_left_assoc,
      braiding_inv_tensorUnit_right]
    monoidal
  simp only [reassoc_of% hpre]
  rw [tensorHom_def'_assoc, ← comp_whiskerRight_assoc, writeVals_run_readVals, whisker_exchange_assoc,
    whiskerRight_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine run_toProg_comp R _ fun r => ?_
  simp only [run_ret, writeVals, writeAnswer, writePair, comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right, tensorHom_def' (writeVals T₂ _)]
  simp only [tensorHom_def]
  monoidal

section

variable {h : CIface.Handler I (O.sum A) Ts} {i₀ : Eff (CIface.empty (C := C)) (Vals Ts)}
  {h₁ : CIface.Handler I (M.sum A) T₁} {i₁ : Eff (CIface.empty (C := C)) (Vals T₁)}
  {h₂ : CIface.Handler M O T₂} {i₂ : Eff (CIface.empty (C := C)) (Vals T₂)}

/-- **A classical converter, simulated by a stack passing some ports on.** -/
def SimulationBeside.hom (s : SimulationBeside h i₀ h₁ i₁ h₂ i₂) :
    Converter.Hom (h.conv i₀) ((h₁.conv i₁).comp (h₂.besideRaw A i₂)) where
  h := stackMap s.f
  init := init_stackMap i₀ i₁ i₂ s.f s.init
  answer R
    | .inl j => by
      rw [beside_inl]
      exact (show Simulation h.restrictL i₀ h₁.restrictL i₁ h₂ i₂ from ⟨s.f, s.init, s.left⟩).hom.answer R j
    | .inr a => beside_inr h h₁ i₁ h₂ i₂ R s.f a (s.right a)

end

/-- Asking the left ports of a sum is asking the left half, renamed. -/
theorem rename_inl {X Y : C} (p : Prog M.iface X Y) :
    p.rename (CIface.inlRelabel M A) = (p.embedL (P' := A.iface)).rename (CIface.sumRelabel M A) := by
  induction p with
  | ret f => rfl
  | call i X pre k ih => simp only [Prog.rename, Prog.embedL, ih]; rfl
  | case X L Rc f k ih => simp only [Prog.rename, Prog.embedL, ih]

/-- `beside` is the converter beside the passed ports, in the core's sense. -/
def CIface.Handler.besideHom (h₂ : CIface.Handler M O T₂) (i₂ : Eff (CIface.empty (C := C)) (Vals T₂)) :
    Converter.Hom (h₂.besideRaw A i₂) (h₂.beside A i₂) where
  h := (λ_ _).inv ≫ (ρ_ _).inv
  init := by simp [CIface.Handler.besideRaw]; monoidal
  answer R
    | .inl j => by
      rw [run_comp_answer, run_iso' (attachRelayIso _ R), run_comp_answer]
      simp only [CIface.Handler.besideRaw]
      rw [rename_inl, run_rename]
      simp [run, attachRelayIso, CIface.sumRelabel, CIface.sumRelabel']
      monoidal
    | .inr a => by
      rw [run_comp_answer, run_iso' (attachRelayIso _ R), run_comp_answer]
      simp [CIface.Handler.besideRaw, run, run_pass, attachRelayIso, CIface.sumRelabel, CIface.sumRelabel']
      monoidal

/-- **A classical converter is equivalent to a stack passing some ports on.** -/
theorem SimulationBeside.equiv {h : CIface.Handler I (O.sum A) Ts} {i₀ : Eff (CIface.empty (C := C)) (Vals Ts)}
    {h₁ : CIface.Handler I (M.sum A) T₁} {i₁ : Eff (CIface.empty (C := C)) (Vals T₁)}
    {h₂ : CIface.Handler M O T₂} {i₂ : Eff (CIface.empty (C := C)) (Vals T₂)}
    (s : SimulationBeside h i₀ h₁ i₁ h₂ i₂) : h.conv i₀ ≈ (h₁.conv i₁).comp (h₂.beside A i₂) :=
  s.hom.equiv.trans (Converter.Equiv.comp_right _ (h₂.besideHom i₂).equiv)

end beside

end ACLang
