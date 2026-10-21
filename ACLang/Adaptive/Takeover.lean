/-
# Active corruption, justified

In HLM an actively corrupted party is the adversary's: what the environment asks there is forwarded
to the adversary, and the adversary answers. In call-return the distinguisher is environment and
adversary at once, and a resource cannot call it back. So the language answers such questions with
`default` (`ACLang.Adaptive.Corrupt`), and the distinguisher, which asked, already knows them.

**The objection.** Is `default` too weak? The adversary might want to pick the answer itself,
having first looked around the whole system.

**The programmed reading** gives it exactly that. Its adversary face has, besides `Leak`, a port
`Program j a`: the next question at `j` is answered with `a`. The distinguisher does
its looking around first, then programs the answer, then asks. Between the question and the answer,
nothing else happens in the system. So this is every strategy of the forwarding reading.

**The theorem.** Both readings are equivalent, for parties (`programmed_equiv`, `corruptible_equiv`)
and for the ideal world's faces (`watchedProgrammed_equiv`, `watched_equiv`):

    programmed  ≈  default ; (κ beside Leak)        default  ≈  programmed ; (hide beside Leak)

* `κ` sits on the outside, on the party's own ports alone; the adversary face passes it by. It keeps
  the programmed answer and watches the corruption port go by. Once the party is actively corrupted,
  it answers the party's questions itself.
* `hide` forgets the `Program` port.

**Whole protocols.** Each `κ` touches only its party's honest ports, so the `κ`s of a protocol's
parties pull out of it (`ACLang.Adaptive.Regroup`): the programmed protocol is the default one with one
converter `π.takeover` on top, and so is the programmed ideal world. `π.takeover` passes corruptions
on, so a distinguisher against the programmed reading is one against the default reading with
`π.takeover` absorbed, at the same advantage (`AdvConstructs.takeover`). Every claim against adaptive
corruption therefore comes with `c.programmed`: it holds in the programmed reading as soon as it
holds.
-/
import ACLang.Adaptive.Corrupt
import ACLang.Target.Simulate
import ACLang.Adaptive.Regroup

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- **Programming a corrupted party's answers**: `Program j a` makes `a` the answer to the next
question at `j`. -/
@[reducible] def CIface.program (O : CIface C) : CIface C where
  Port := O.Port
  Q := O.A
  A _ := Unit
  canQ := O.canA
  canA _ := inferInstance

/-- A programmed answer, if any. -/
abbrev Reply (O : CIface C) := Option ((j : O.Port) × O.A j)

variable {I O A : CIface C} [DecidableEq O.Port]

/-- The answer at `j`: the programmed one, if it was programmed for `j`, else `default`. -/
def reply (dflt : ∀ j, O.A j) : Reply O → ∀ j, O.A j
  | some ⟨j', a⟩, j => if h : j' = j then h ▸ a else dflt j
  | none, j => dflt j

@[simp] theorem reply_none (dflt : ∀ j, O.A j) (j : O.Port) : reply dflt none j = dflt j := rfl

variable [CanHold C (Reply O)]

/-! ## The programmed reading -/

variable {Ts : List (RegTy C)} [CanHold C (Vals Ts)] [CanHold C (List (Event O))]

/-- **A party's engine, programmed**: as `corruptible`, but once actively corrupted the party's
questions get the programmed answers. -/
def CIface.Handler.programmed (m : Mode) (dflt : ∀ j, O.A j) (n : Nat) (h : CIface.Handler I O Ts) :
    CIface.Handler (I.sum (CIface.corruptions n))
      (((O.sum CIface.corruption).sum O.program).sum (O.leak (Vals Ts)))
      (corruptState Ts O ++ [RegTy.of (Reply O)]) :=
  fun j q s => match j, q, s with
    | .inl (.inl (.inl j)), q, (v, c, hist, r, ()) =>
      if c && m == .active then pure (reply dflt r j, (v, c, hist, none, ()))
      else do
        let (a, v') ← (h j q v).left
        pure (a, (v', c, hist ++ [⟨j, q, a⟩], r, ()))
    | .inl (.inl (.inr ())), (), (v, _, hist, r, ()) => do
      (List.finRange n).forM fun w => Eff.query (I := I.sum (CIface.corruptions n)) (.inr w) ()
      pure ((), (v, true, hist, r, ()))
    | .inl (.inr j), a, (v, c, hist, _, ()) => pure ((), (v, c, hist, some ⟨j, a⟩, ()))
    | .inr (), (), s@(v, c, hist, _, ()) => pure (if c then some (v, hist) else none, s)

/-- It starts as the party does, nothing programmed. -/
def programmedInit (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    Eff (CIface.empty (C := C)) (Vals (corruptState Ts O ++ [RegTy.of (Reply O)])) := do
  let v ← init
  pure (v, false, [], none, ())

/-- **The ideal world's face at a party, programmed**: as `watched`, but once the party is actively
corrupted its questions get the answers the simulator programmed. -/
def CIface.watchedProgrammed (O : CIface C) [DecidableEq O.Port] [CanHold C (Reply O)]
    [CanHold C (List (Event O))] (m : Mode) (dflt : ∀ j, O.A j) (seen : Bool) :
    CIface.Handler O (((O.sum CIface.corruption).sum O.program).sum O.watch)
      (watchState O ++ [RegTy.of (Reply O)]) :=
  fun j q s => match j, q, s with
    | .inl (.inl (.inl j)), q, (c, hist, r, ()) =>
      if c && m == .active then pure (reply dflt r j, (c, hist, none, ()))
      else do
        let a ← Eff.query j q
        pure (a, (c, hist ++ [⟨j, q, a⟩], r, ()))
    | .inl (.inl (.inr ())), (), (_, hist, r, ()) => pure ((), (true, hist, r, ()))
    | .inl (.inr j), a, (c, hist, _, ()) => pure ((), (c, hist, some ⟨j, a⟩, ()))
    | .inr .leak, (), s@(c, hist, _, ()) => pure (if seen || c then hist else [], s)
    | .inr (.inside j), q, s@(c, _, _, ()) =>
      if c && m == .active then do
        let a ← Eff.query j q
        pure (some a, s)
      else pure (none, s)

/-! ## Between the readings -/

/-- **`κ`**: the programmed reading, from the default one. It keeps the programmed answer and
whether the party is corrupted; once it is actively, `κ` answers the party's questions. -/
def takeover (m : Mode) (dflt : ∀ j, O.A j) :
    CIface.Handler (O.sum CIface.corruption) ((O.sum CIface.corruption).sum O.program)
      [RegTy.of (Reply O), RegTy.of (C := C) Bool] :=
  fun j q s => match j, q, s with
    | .inl (.inl j), q, (r, c, ()) =>
      if c && m == .active then pure (reply dflt r j, (none, c, ()))
      else do
        let a ← Eff.query (I := O.sum CIface.corruption) (.inl j) q
        pure (a, (r, c, ()))
    | .inl (.inr ()), (), (r, _, ()) => do
      let _ ← Eff.query (I := O.sum CIface.corruption) (.inr ()) ()
      pure ((), (r, true, ()))
    | .inr j, a, (_, c, ()) => pure ((), (some ⟨j, a⟩, c, ()))

/-- `κ` starts with nothing programmed, nobody corrupted. -/
def takeoverInit : Eff (CIface.empty (C := C)) (Vals [RegTy.of (Reply O), RegTy.of (C := C) Bool]) :=
  pure (none, false, ())

/-- **`hide`**: the default reading, from the programmed one. It forgets the `Program` port. -/
def hide : CIface.Handler ((O.sum CIface.corruption).sum O.program) (O.sum CIface.corruption) [] :=
  fun j q s => do
    let a ← Eff.query (I := (O.sum CIface.corruption).sum O.program) (.inl j) q
    pure (a, s)

/-! ## The theorems

Each is a simulation (`CIface.Handler.equiv_comp`): a map of states, and an equation between Lean
code at every port, which `simp` checks case by case. -/

set_option hygiene false in
/-- Check the equations port by port: each question at the type the handlers read it at, the party
corrupted or not, actively or not. -/
local macro "by_ports" : tactic => `(tactic| (
  all_goals first | (change O.Q _ at q) | (cases q) | (change I.Q _ at q) | (change O.A _ at q)
  all_goals (try cases c) <;> (try cases m) <;>
    simp [CIface.Handler.programmed, CIface.Handler.corruptible, CIface.watchedProgrammed,
      CIface.watched, CIface.Handler.restrictL, takeover, hide, Eff.query, Eff.interp]))

/-- **The programmed reading is the default one, with `κ` on the outside.** -/
theorem programmed_equiv (m : Mode) (dflt : ∀ j, O.A j) (n : Nat) (h : CIface.Handler I O Ts)
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    (h.programmed m dflt n).conv (programmedInit init) ≈
      ((h.corruptible m dflt n).conv (corruptInit init)).comp
        ((takeover m dflt).beside (O.leak (Vals Ts)) takeoverInit) := by
  refine CIface.Handler.equiv_beside _ _ _ _ _ _
    (fun ⟨v, c, hist, r, ()⟩ => ((r, c, ()), (v, c, hist, ())))
    (by simp [programmedInit, corruptInit, takeoverInit]) ?_ ?_
  · rintro ((j | ⟨⟩) | j) q ⟨v, c, hist, r, ⟨⟩⟩
    by_ports
  · rintro ⟨⟩ q ⟨v, c, hist, r, ⟨⟩⟩
    by_ports

/-- **The default reading is the programmed one, with `hide` on the outside.** -/
theorem corruptible_equiv (m : Mode) (dflt : ∀ j, O.A j) (n : Nat) (h : CIface.Handler I O Ts)
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    (h.corruptible m dflt n).conv (corruptInit init) ≈
      ((h.programmed m dflt n).conv (programmedInit init)).comp
        ((hide (O := O)).beside (O.leak (Vals Ts)) (pure PUnit.unit)) := by
  refine CIface.Handler.equiv_beside _ _ _ _ _ _
    (fun ⟨v, c, hist, ()⟩ => (⟨⟩, (v, c, hist, none, ())))
    (by simp [programmedInit, corruptInit]) ?_ ?_
  · rintro (j | ⟨⟩) q ⟨v, c, hist, ⟨⟩⟩
    by_ports
  · rintro ⟨⟩ q ⟨v, c, hist, ⟨⟩⟩
    by_ports

/-- **The ideal world's face, programmed, is the default one with `κ` on the outside.** -/
theorem watchedProgrammed_equiv (m : Mode) (dflt : ∀ j, O.A j) (seen : Bool) :
    (O.watchedProgrammed m dflt seen).conv (pure (false, [], none, ())) ≈
      ((O.watched m dflt seen).conv (pure (false, [], ()))).comp
        ((takeover m dflt).beside O.watch takeoverInit) := by
  refine CIface.Handler.equiv_beside _ _ _ _ _ _ (fun ⟨c, hist, r, ()⟩ => ((r, c, ()), (c, hist, ())))
    (by simp [takeoverInit]) ?_ ?_
  · rintro ((j | ⟨⟩) | j) q ⟨c, hist, r, ⟨⟩⟩
    by_ports
  · rintro (_ | j) q ⟨c, hist, r, ⟨⟩⟩
    by_ports

/-- **The ideal world's face is the programmed one, with `hide` on the outside.** -/
theorem watched_equiv (m : Mode) (dflt : ∀ j, O.A j) (seen : Bool) :
    (O.watched m dflt seen).conv (pure (false, [], ())) ≈
      ((O.watchedProgrammed m dflt seen).conv (pure (false, [], none, ()))).comp
        ((hide (O := O)).beside O.watch (pure PUnit.unit)) := by
  refine CIface.Handler.equiv_beside _ _ _ _ _ _ (fun ⟨c, hist, ()⟩ => (⟨⟩, (c, hist, none, ())))
    (by simp) ?_ ?_
  · rintro (j | ⟨⟩) q ⟨c, hist, ⟨⟩⟩
    by_ports
  · rintro (_ | j) q ⟨c, hist, ⟨⟩⟩
    by_ports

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
theorem takeover_transparent {ι : Type} [DecidableEq O.Port] (p : ι) (m : Mode) (dflt : ∀ j, O.A j) :
    ((takeover m dflt).conv takeoverInit).Transparent (Sum.elim (fun _ => none) fun _ => some p)
      (Sum.elim (Sum.elim (fun _ => none) fun _ => some p) fun _ => none) := by
  refine CIface.Handler.conv_transparent (I := O.sum CIface.corruption)
    (O := (O.sum CIface.corruption).sum O.program) _ _ _ ?_
  rintro ((j | u) | j) q ⟨r, c, ⟨⟩⟩
  · change O.Q j at q
    simp only [takeover]
    split
    · trivial
    · exact Eff.AsksOnly.bind (by simp [lab]) fun _ => trivial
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

/-- Nobody attacking, the programming ports are idle. -/
@[reducible] def idleBeside (Pr Z : Interface C) : Converter (Pr ⊕ᵢ Z) Z :=
  ((idle Pr).par (Converter.id Z)).comp (Converter.relay (Relabel.leftUnitor Z))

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
