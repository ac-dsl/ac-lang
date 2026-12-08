/-
# Fusing classical systems

A world the language builds is classical resources with classical converters stacked on them,
relays between. Each such stack is equivalent to *one* classical resource, whose handler is the
converters' code with the resources' handlers substituted for its questions: a Lean function. A
proof about the world is then a proof about that function.
-/
import ACLang.Target.Simulate.Basic
import AC.System.Unfold
import ACLang.Target.Fuse.Rename
import ACLang.Target.Ports

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-! ## A classical resource is its converter, on nothing -/

omit [SymmetricCategory C] [Model C] [Classical C] in
/-- A program that asks nothing, run against any resource, is its closed form beside the state. -/
theorem run_eq_close {P : Interface C} [IsEmpty P.Port] (R : Resource P) :
    {A B : C} → (p : Prog P A B) → run R p = p.close ▷ R.State
  | _, _, .ret _ => rfl
  | _, _, .call i _ _ _ => (IsEmpty.false i).elim
  | _, _, @Prog.case _ _ _ _ _ _ X inst L Rc f k => by
    simp only [run, Prog.close, run_eq_close R, Register.case_whiskerRight]

omit [SymmetricCategory C] [Model C] [Classical C] in
/-- Substituting into a program that asks nothing, and evaluating: the program closed, beside the
substitution's state. -/
theorem eval_subst_close {Q : Interface C} [IsEmpty Q.Port] {T : C}
    (σ : ∀ j, Prog (Interface.empty (C := C)) (Q.In j ⊗ T) (Q.Out j ⊗ T)) :
    {A B : C} → (p : Prog Q A B) → (subst σ p).eval = p.close ▷ T
  | _, _, .ret _ => rfl
  | _, _, .call i _ _ _ => (IsEmpty.false i).elim
  | _, _, @Prog.case _ _ _ _ _ _ X inst L Rc f k => by
    simp only [subst, Prog.eval, Prog.close, eval_precomp, Register.case_whiskerRight]
    exact congrArg _ (funext fun x => by rw [eval_subst_close σ (k x)])

/-- The core's empty interface, as the empty classical face. -/
def emptyRelabel : Relabel Interface.empty (CIface.empty (C := C)).iface where
  f := id
  hIn i := i.elim
  hOut i := i.elim

variable {O : CIface C} {Ts : List (RegTy C)}

/-- **A classical resource is its classical converter**, on nothing. -/
theorem res_equiv_conv (init : Eff (CIface.empty (C := C)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) :
    (h.res init).toConv ≈ (Converter.relay emptyRelabel).comp (h.conv init) := by
  refine equiv_of_hom (Resource.toConv_toRes _) rfl
    { h := (ρ_ _).inv
      init := ?_
      step := fun j => ?_ }
  · simp only [Converter.toRes, Converter.comp, Converter.relay, CIface.Handler.conv, CIface.Handler.res]
    rw [rightUnitor_inv_naturality, unitors_inv_equal]
    simp
  · simp only [eval_comp, eval_precomp, Prog.eval_ret, CIface.Handler.res, CIface.Handler.conv]
    rw [eval_subst_close (Q := (CIface.empty (C := C)).iface)]
    simp only [MonoidalCategory.whiskerLeft_rightUnitor_inv, Category.assoc, Iso.hom_inv_id_assoc,
      rightUnitor_inv_naturality_assoc]
/-- **A resource on a classical sum, read on the core's sum, is it behind the relay** between the two:
the language's resources are classical resources behind a relay. -/
theorem unsum_equiv {I J : CIface C} (R : Resource (I.sum J).iface) :
    (CIface.unsum R).toConv ≈ R.toConv.comp (Converter.relay (CIface.sumRelabel I J)) := by
  refine equiv_of_hom (Resource.toConv_toRes _) rfl
    { h := (λ_ _).inv
      init := ?_
      step := ?_ }
  · simp only [Converter.toRes, Converter.comp, Converter.relay, CIface.unsum, Resource.toConv]
    rw [leftUnitor_inv_naturality]
    simp
  · rintro (i | j)
    all_goals
      simp only [Prog.eval_ret, CIface.unsum, Resource.toConv, subst, Prog.whiskerLeft, Prog.precomp,
        Prog.comp, id_eq, eqToHom_refl, Category.id_comp, Category.assoc]
      monoidal

/-! ## Stacks of classical converters, fused -/

namespace Vals

/-- Two states, one after the other. -/
def append : (T₂ T₁ : List (RegTy C)) → Vals T₂ → Vals T₁ → Vals (T₂ ++ T₁)
  | [], _, _, v₁ => v₁
  | _ :: T₂, T₁, (x, v₂), v₁ => (x, append T₂ T₁ v₂ v₁)

/-- A state cut in two. -/
def split : (T₂ T₁ : List (RegTy C)) → Vals (T₂ ++ T₁) → Vals T₂ × Vals T₁
  | [], _, v => (⟨⟩, v)
  | _ :: T₂, T₁, (x, v) => ((x, (split T₂ T₁ v).1), (split T₂ T₁ v).2)

@[simp] theorem split_append : (T₂ T₁ : List (RegTy C)) → (v₂ : Vals T₂) → (v₁ : Vals T₁) →
    split T₂ T₁ (append T₂ T₁ v₂ v₁) = (v₂, v₁)
  | [], _, ⟨⟩, _ => rfl
  | _ :: T₂, T₁, (x, v₂), v₁ => by simp [append, split, split_append T₂ T₁ v₂ v₁]

end Vals

variable {I M A : CIface C} {T₁ T₂ : List (RegTy C)}

/-- **A stack of two classical converters, as one**: the upper one's code, the lower one's handler
substituted for its questions; the upper one's state, then the lower one's. -/
def CIface.Handler.stack (h₁ : CIface.Handler I M T₁) (h₂ : CIface.Handler M O T₂) :
    CIface.Handler I O (T₂ ++ T₁) :=
  fun j q v => (fun r => (r.1.1, Vals.append T₂ T₁ r.1.2 r.2)) <$>
    (h₂ j q (Vals.split T₂ T₁ v).1).interp h₁ (Vals.split T₂ T₁ v).2

/-- The stack's preparation: the lower converter's, then the upper one's. -/
def Eff.stackInit (i₁ : Eff (CIface.empty (C := C)) (Vals T₁)) (i₂ : Eff (CIface.empty (C := C)) (Vals T₂)) :
    Eff (CIface.empty (C := C)) (Vals (T₂ ++ T₁)) := do
  let v₁ ← i₁
  let v₂ ← i₂
  pure (Vals.append T₂ T₁ v₂ v₁)

/-- **A stack of classical converters is one classical converter.** -/
theorem stack_equiv (h₁ : CIface.Handler I M T₁) (i₁ : Eff (CIface.empty (C := C)) (Vals T₁))
    (h₂ : CIface.Handler M O T₂) (i₂ : Eff (CIface.empty (C := C)) (Vals T₂)) :
    (h₁.stack h₂).conv (Eff.stackInit i₁ i₂) ≈ (h₁.conv i₁).comp (h₂.conv i₂) :=
  Simulation.equiv
    { f := Vals.split T₂ T₁
      init := by simp [Eff.stackInit]
      step := fun j q v => by simp [CIface.Handler.stack, Functor.map_map] }

/-- **A classical converter beside ports it passes on, on another, as one.** At the ports the upper
converter answers, the stack; at the others, the lower converter, the upper one's state untouched. -/
def CIface.Handler.besideStack (h₁ : CIface.Handler I (M.sum A) T₁) (h₂ : CIface.Handler M O T₂) :
    CIface.Handler I (O.sum A) (T₂ ++ T₁)
  | .inl j, q, v => (fun r => (r.1.1, Vals.append T₂ T₁ r.1.2 r.2)) <$>
      (h₂ j q (Vals.split T₂ T₁ v).1).interp h₁.restrictL (Vals.split T₂ T₁ v).2
  | .inr a, q, v => (fun r => (r.1, Vals.append T₂ T₁ (Vals.split T₂ T₁ v).1 r.2)) <$>
      h₁ (.inr a) q (Vals.split T₂ T₁ v).2

/-- **A classical converter beside, on another, is one classical converter.** -/
theorem besideStack_equiv (h₁ : CIface.Handler I (M.sum A) T₁) (i₁ : Eff (CIface.empty (C := C)) (Vals T₁))
    (h₂ : CIface.Handler M O T₂) (i₂ : Eff (CIface.empty (C := C)) (Vals T₂)) :
    (h₁.besideStack h₂).conv (Eff.stackInit i₁ i₂) ≈ (h₁.conv i₁).comp (h₂.beside A i₂) :=
  SimulationBeside.equiv
    { f := Vals.split T₂ T₁
      init := by simp [Eff.stackInit]
      left := fun j q v => by simp [CIface.Handler.besideStack, Functor.map_map]
      right := fun a q v => by simp [CIface.Handler.besideStack, Functor.map_map] }

/-! ## The steps of fusion, in `SysQ`

A world is fused piece by piece, keeping it as one classical resource behind a relay,
`(h.res i).toConv.q ≫ (relay b).q`: a relay on top joins `b`; a classical converter on top is
substituted into `h`; one beside some ports likewise. -/

omit [Classical C] in
/-- The identity relay is the identity. -/
theorem q_relay_id (P : Interface C) : (Converter.relay (Relabel.id P)).q = 𝟙 P.q := by
  rw [q_relay_congr (m' := (Relabel.leftUnitorInv P).comp (Relabel.leftUnitor P)) (fun _ => rfl),
    ← q_relay_comp]
  exact (λ_ P.q).inv_hom_id

/-- A classical resource behind a relay is the resource answering the relay's ports. -/
@[reassoc] theorem fuse_mapPorts {O' : CIface C} {Ts : List (RegTy C)} (r : CRelabel O O')
    (i : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) :
    (h.res i).toConv.q ≫ (Converter.relay r.toRelabel).q = ((h.mapPorts r).res i).toConv.q := by
  rw [Converter.q_eq_q.2 (res_equiv_conv i h), Converter.q_eq_q.2 (res_equiv_conv i (h.mapPorts r)),
    Converter.q_comp, Converter.q_comp, Category.assoc, ← Converter.q_comp (h.conv i),
    Converter.q_eq_q.2 (conv_comp_relay r i h)]

/-- **A classical converter on a classical resource behind a relay**: one classical resource. -/
@[reassoc] theorem fuse_conv {M O' : CIface C} {Ts Tc : List (RegTy C)} (r : CRelabel O M)
    (i : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts)
    (ic : Eff (CIface.empty (C := C)) (Vals Tc)) (c : CIface.Handler M O' Tc) :
    (h.res i).toConv.q ≫ (Converter.relay r.toRelabel).q ≫ (c.conv ic).q =
      ((h.stack (c.mapAsks r)).res (Eff.stackInit i ic)).toConv.q := by
  rw [← Converter.q_comp (Converter.relay _), Converter.q_eq_q.2 (relay_comp_conv r ic c),
    Converter.q_eq_q.2 (res_equiv_conv i h), Converter.q_eq_q.2 (res_equiv_conv _ (h.stack _)),
    Converter.q_comp, Converter.q_comp, Category.assoc, ← Converter.q_comp (h.conv i),
    Converter.q_eq_q.2 (stack_equiv h i (c.mapAsks r) ic)]

/-- **A classical converter beside the ports `A`, on a classical resource behind a relay**: one
classical resource, behind the relay from the classical sum. -/
@[reassoc] theorem fuse_beside {M O' : CIface C} {Ts Tc : List (RegTy C)} (r : CRelabel O (M.sum A))
    (i : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts)
    (ic : Eff (CIface.empty (C := C)) (Vals Tc)) (c : CIface.Handler M O' Tc) :
    (h.res i).toConv.q ≫ (Converter.relay r.toRelabel).q ≫ (Converter.relay (CIface.sumRelabel M A)).q ≫
        ((c.conv ic).q ▷ A.iface.q) =
      (((h.mapPorts r).besideStack c).res (Eff.stackInit i ic)).toConv.q ≫
        (Converter.relay (CIface.sumRelabel O' A)).q := by
  rw [← Category.assoc (h.res i).toConv.q, fuse_mapPorts r i h,
    Converter.q_eq_q.2 (res_equiv_conv i (h.mapPorts r)),
    Converter.q_eq_q.2 (res_equiv_conv _ ((h.mapPorts r).besideStack c)), Converter.q_comp,
    Converter.q_comp, Category.assoc, Category.assoc,
    Converter.q_eq_q.2 (besideStack_equiv (h.mapPorts r) i c ic)]
  simp only [CIface.Handler.beside, Converter.q_comp, Converter.q_parL, Category.assoc, q_relay_comp]
  rw [q_relay_congr (m' := Relabel.id _) (by rintro (_ | _) <;> rfl), q_relay_id, Category.comp_id]

/-! ## The same, for converters: what `fuse` chains

The tactic keeps a system as `(relay a).q ≫ (h.conv i).q ≫ (relay b).q`, one classical converter
between two relays, and absorbs what comes next. -/

/-- **Absorb a classical converter**: the relay below it renames its questions; the two converters
stack. The relay is taken as it stands, its ports' types given: `fuse` never rewrites it. -/
@[reassoc] theorem fuse_conv_q {I M O' : CIface C} {Ts Tc : List (RegTy C)} (m : Relabel O.iface M.iface)
    (hQ : ∀ j, O.Q (m.f j) = M.Q j) (hA : ∀ j, O.A (m.f j) = M.A j)
    (i : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler I O Ts)
    (ic : Eff (CIface.empty (C := C)) (Vals Tc)) (c : CIface.Handler M O' Tc) :
    (h.conv i).q ≫ (Converter.relay m).q ≫ (c.conv ic).q =
      ((h.stack (c.mapAsks ⟨m.f, hQ, hA⟩)).conv (Eff.stackInit i ic)).q := by
  rw [← Converter.q_comp (Converter.relay _), Converter.q_eq_q.2 (relay_comp_conv ⟨m.f, hQ, hA⟩ ic c),
    ← Converter.q_comp, Converter.q_eq_q.2 (stack_equiv h i _ ic)]

/-- **Absorb a classical converter beside the ports `A`.** -/
@[reassoc] theorem fuse_beside_q {I M O' : CIface C} {Ts Tc : List (RegTy C)}
    (m : Relabel O.iface (M.iface ⊕ᵢ A.iface)) (hQ : ∀ j, O.Q (m.f j) = (M.sum A).Q j)
    (hA : ∀ j, O.A (m.f j) = (M.sum A).A j)
    (i : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler I O Ts)
    (ic : Eff (CIface.empty (C := C)) (Vals Tc)) (c : CIface.Handler M O' Tc) :
    (h.conv i).q ≫ (Converter.relay m).q ≫ ((c.conv ic).q ▷ A.iface.q) =
      (((h.mapPorts ⟨m.f, hQ, hA⟩).besideStack c).conv (Eff.stackInit i ic)).q ≫
        (Converter.relay (CIface.sumRelabel O' A)).q := by
  rw [show (Converter.relay m).q = (Converter.relay (CRelabel.toRelabel ⟨m.f, hQ, hA⟩)).q ≫
      (Converter.relay (CIface.sumRelabel M A)).q by rw [q_relay_comp]; exact q_relay_congr fun _ => rfl,
    ← Category.assoc (h.conv i).q, ← Category.assoc (h.conv i).q, ← Converter.q_comp (h.conv i),
    Converter.q_eq_q.2 (conv_comp_relay _ i h), Category.assoc,
    Converter.q_eq_q.2 (besideStack_equiv (h.mapPorts _) i c ic)]
  simp only [CIface.Handler.beside, Converter.q_comp, Converter.q_parL, Category.assoc, q_relay_comp]
  rw [q_relay_congr (m' := Relabel.id _) (by rintro (_ | _) <;> rfl), q_relay_id, Category.comp_id]

/-- **The last relay, onto a classical face**: the resource's ports renamed. -/
theorem fuse_mapPorts_q {Ts : List (RegTy C)} (m : Relabel O.iface A.iface) (hQ : ∀ j, O.Q (m.f j) = A.Q j)
    (hA : ∀ j, O.A (m.f j) = A.A j) (i : Eff (CIface.empty (C := C)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) :
    (h.res i).toConv.q ≫ (Converter.relay m).q = ((h.mapPorts ⟨m.f, hQ, hA⟩).res i).toConv.q :=
  fuse_mapPorts ⟨m.f, hQ, hA⟩ i h

/-- The same onto the classical face `A` of an interface `X`, `ρ` and `ρ'` between them. -/
theorem fuse_mapPorts_conj_q {X : Interface C} {Ts : List (RegTy C)} (m : Relabel O.iface X)
    (ρ : Relabel A.iface X) (ρ' : Relabel X A.iface) (hρ : ∀ j, ρ'.f (ρ.f j) = j)
    (hQ : ∀ j, O.Q (m.f (ρ'.f j)) = A.Q j) (hA : ∀ j, O.A (m.f (ρ'.f j)) = A.A j)
    (i : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) :
    (h.res i).toConv.q ≫ (Converter.relay m).q =
      ((h.mapPorts ⟨fun j => m.f (ρ'.f j), hQ, hA⟩).res i).toConv.q ≫ (Converter.relay ρ).q := by
  rw [q_relay_congr (m' := (m.comp ρ').comp ρ) fun j => congrArg m.f (hρ j).symm, ← q_relay_comp,
    ← Category.assoc]
  exact congrArg (· ≫ _) (fuse_mapPorts ⟨_, hQ, hA⟩ i h)

/-- A classical resource is the relay from nothing, then its converter. -/
@[reassoc] theorem fuse_res_q (i : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) :
    (h.res i).toConv.q = (Converter.relay emptyRelabel).q ≫ (h.conv i).q := by
  rw [← Converter.q_comp]; exact Converter.q_eq_q.2 (res_equiv_conv i h)

/-- A resource on a classical sum, read on the core's sum. -/
theorem fuse_unsum_q {J K : CIface C} (R : Resource (J.sum K).iface) :
    (CIface.unsum R).toConv.q = R.toConv.q ≫ (Converter.relay (CIface.sumRelabel J K)).q := by
  rw [← Converter.q_comp]; exact Converter.q_eq_q.2 (unsum_equiv R)

/-- The classical converter that does nothing, on nothing. -/
def CIface.Handler.none : CIface.Handler (CIface.empty (C := C)) CIface.empty [] := fun j => j.elim

/-- The empty classical face, back to the core's empty interface. -/
def emptyRelabel' : Relabel (CIface.empty (C := C)).iface Interface.empty where
  f := id
  hIn i := i.elim
  hOut i := i.elim

/-- **Start**: a relay out of nothing is the converter that does nothing, between relays. -/
@[reassoc] theorem fuse_start_q {P : Interface C} (m : Relabel Interface.empty P) :
    (Converter.relay m).q = (Converter.relay emptyRelabel).q ≫
      (CIface.Handler.none.conv (pure (PUnit.unit : Vals ([] : List (RegTy C))))).q ≫ (Converter.relay (emptyRelabel'.comp m)).q := by
  have hn : CIface.Handler.none.conv (pure (PUnit.unit : Vals ([] : List (RegTy C)))) ≈ Converter.id (CIface.empty (C := C)).iface :=
    Converter.Hom.equiv
      { h := 𝟙 _
        init := by simp [CIface.Handler.conv]; rfl
        answer := fun _ j => j.elim }
  rw [Converter.q_eq_q.2 hn, Converter.q_id, Category.id_comp, q_relay_comp]
  exact q_relay_congr fun j => (m.f j).elim

omit [Classical C] in
/-- A converter beside two interfaces, beside their sum. -/
theorem q_whiskerRight_whiskerRight {P Q : Interface C} (f : P.q ⟶ Q.q) (X Y : Interface C) :
    f ▷ X.q ▷ Y.q = (Converter.relay (Relabel.assoc P X Y)).q ≫ (f ▷ (X ⊕ᵢ Y).q) ≫
      (Converter.relay (Relabel.assocInv Q X Y)).q := by
  rw [← q_assoc_hom, ← q_assoc_inv]
  exact (by simp [MonoidalCategory.whiskerRight_tensor] :
    f ▷ X.q ▷ Y.q = (α_ P.q X.q Y.q).hom ≫ (f ▷ (X.q ⊗ Y.q)) ≫ (α_ Q.q X.q Y.q).inv)

omit [Classical C] in
/-- A converter beside `X`, beside an interface relabelled to `X` and back. -/
theorem q_whiskerRight_conj {P Q X A : Interface C} (f : P.q ⟶ Q.q) (ρ : Relabel A X) (ρ' : Relabel X A)
    (hρ : ∀ j, ρ'.f (ρ.f j) = j) :
    f ▷ X.q = (Converter.relay ((Relabel.id P).sum ρ')).q ≫ (f ▷ A.q) ≫
      (Converter.relay ((Relabel.id Q).sum ρ)).q := by
  rw [← q_parR_relay, ← q_parR_relay, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp,
    q_relay_comp, q_relay_congr (m' := Relabel.id X) hρ, q_relay_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

omit [Classical C] in
/-- `parR`, as `parL` between braidings. -/
theorem q_parR_braid {P Q : Interface C} (X : Interface C) (β : Converter P Q) :
    (Converter.parR X β).q = (Converter.relay (Relabel.braid X P)).q ≫ (β.q ▷ X.q) ≫
      (Converter.relay (Relabel.braid Q X)).q := by
  rw [Converter.q_parR, ← q_braid, ← q_braid, ← BraidedCategory.braiding_naturality_right_assoc,
    SymmetricCategory.symmetry, Category.comp_id]

/-! ## Converters

A line between two classical faces, a converter rather than a world, fuses the same way: it
starts with the relay that does nothing, and its last relays are absorbed into the questions and
ports of the one converter left. Two classical converters are then equal when a map on states
carries one's code to the other's (`conv_equiv_of_map`). -/

/-- A classical converter is the relay that does nothing, then itself. -/
theorem fuse_conv_start_q {Tc : List (RegTy C)} (i : Eff (CIface.empty (C := C)) (Vals Tc))
    (h : CIface.Handler I O Tc) : (h.conv i).q = (Converter.relay (Relabel.id I.iface)).q ≫ (h.conv i).q := by
  rw [q_relay_id, Category.id_comp]

omit [Classical C] in
/-- The relay that does nothing, between two pieces. -/
theorem fuse_relay_id_q {X Y : Interface C} {Z : AC.SysQ C} (f : X.q ⟶ Y.q) (g : Y.q ⟶ Z) :
    f ≫ g = f ≫ (Converter.relay (Relabel.id Y)).q ≫ g := by
  rw [q_relay_id, Category.id_comp]

omit [Classical C] in
/-- The relay that does nothing, after the last piece. -/
theorem fuse_relay_id_end_q {X : AC.SysQ C} {Y : Interface C} (f : X ⟶ Y.q) :
    f = f ≫ (Converter.relay (Relabel.id Y)).q := by
  rw [q_relay_id, Category.comp_id]

/-- **The relays around a classical converter, absorbed**: its questions and its ports renamed. -/
theorem fuse_conv_end_q {N O' : CIface C} {Tc : List (RegTy C)} (e : Relabel N.iface I.iface)
    (hQe : ∀ j, N.Q (e.f j) = I.Q j) (hAe : ∀ j, N.A (e.f j) = I.A j) (b : Relabel O.iface O'.iface)
    (hQ : ∀ j, O.Q (b.f j) = O'.Q j) (hA : ∀ j, O.A (b.f j) = O'.A j)
    (i : Eff (CIface.empty (C := C)) (Vals Tc)) (h : CIface.Handler I O Tc) :
    (Converter.relay e).q ≫ (h.conv i).q ≫ (Converter.relay b).q =
      (((h.mapPorts ⟨b.f, hQ, hA⟩).mapAsks ⟨e.f, hQe, hAe⟩).conv i).q := by
  rw [← Converter.q_comp (h.conv i), Converter.q_eq_q.2 (conv_comp_relay ⟨b.f, hQ, hA⟩ i h),
    ← Converter.q_comp, Converter.q_eq_q.2 (relay_comp_conv ⟨e.f, hQe, hAe⟩ i _)]

/-- The classical converter that asks what it is asked. -/
def CIface.Handler.fwd (I : CIface C) : CIface.Handler I I [] :=
  fun j q _ => .ask j q fun a => .pure (a, PUnit.unit)

theorem Eff.interp_fwd {α : Type} (c : Eff I α) :
    c.interp (CIface.Handler.fwd I) PUnit.unit = (fun a => (a, PUnit.unit)) <$> c := by
  induction c with
  | pure a => rfl
  | draw X k ih => exact congrArg (Eff.draw X) (funext ih)
  | ask j q k ih => exact congrArg (Eff.ask j q) (funext ih)

/-- **Two classical converters are equal** when a map on states carries one's preparation and
steps to the other's. -/
theorem conv_equiv_of_map {Ts Ts' : List (RegTy C)} {i : Eff (CIface.empty (C := C)) (Vals Ts)}
    {i' : Eff (CIface.empty (C := C)) (Vals Ts')} {h : CIface.Handler I O Ts} {h' : CIface.Handler I O Ts'}
    (f : Vals Ts → Vals Ts') (hi : f <$> i = i')
    (hs : ∀ j q v, (fun y => (y.1, f y.2)) <$> h j q v = h' j q (f v)) : h.conv i ≈ h'.conv i' := by
  have stack {Ts : List (RegTy C)} {i : Eff (CIface.empty (C := C)) (Vals Ts)} {h : CIface.Handler I O Ts}
      (f : Vals Ts → Vals Ts') (hi : f <$> i = i')
      (hs : ∀ j q v, (fun y => (y.1, f y.2)) <$> h j q v = h' j q (f v)) :
      h.conv i ≈ ((CIface.Handler.fwd I).conv (pure PUnit.unit)).comp (h'.conv i') :=
    Simulation.equiv
      { f := fun v => (f v, PUnit.unit)
        init := by rw [← hi]; simp
        step := fun j q v => by
          rw [Eff.interp_fwd, ← hs, Functor.map_map, Functor.map_map] }
  exact (stack f hi hs).trans (stack id (by simp) fun _ _ _ => by simp).symm

end ACLang
