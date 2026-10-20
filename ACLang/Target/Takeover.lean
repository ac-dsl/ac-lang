/-
# Active corruption, justified

In HLM an actively corrupted party is the adversary's: what the environment asks there is forwarded
to the adversary, and the adversary answers. In call-return the distinguisher is environment and
adversary at once, and a resource cannot call it back. So the language answers such questions with
`default` (`ACLang.Target.Corrupt`), and the distinguisher, which asked, already knows them.

**The objection.** Is `default` too weak? The adversary might want to pick the answer itself,
having first looked around the whole system.

**The programmed reading** gives it exactly that. Its adversary face has, besides `Leak` and the
inside, a port `Program j a`: the next question at `j` is answered with `a`. The distinguisher does
its looking around first, then programs the answer, then asks. Between the question and the answer,
nothing else happens in the system. So this is every strategy of the forwarding reading.

**The theorem.** Both readings are equivalent, for parties (`programmed_equiv`, `corruptible_equiv`)
and for the ideal world's faces (`watchedProgrammed_equiv`, `watched_equiv`):

    programmed  ≈  default ; κ        default  ≈  programmed ; hide

* `κ` sits on the outside. It keeps the programmed answer and watches the corruption port go by. Once
  the party is actively corrupted, it answers the party's questions itself.
* `hide` forgets the `Program` port.

Both are converters on the distinguisher's side, so a distinguisher against one reading is a
distinguisher against the other, with the same advantage.
-/
import ACLang.Target.Corrupt
import ACLang.Target.Simulate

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

/-- **A corruptible party, programmed**: as `corruptible`, but once actively corrupted the party's
questions get the programmed answers. -/
def CIface.Handler.programmed (m : Mode) (dflt : ∀ j, O.A j) (h : CIface.Handler I O Ts) :
    CIface.Handler I ((O.sum CIface.corruption).sum ((CIface.adv I O (Vals Ts)).sum O.program))
      (corruptState Ts O ++ [RegTy.of (Reply O)]) :=
  fun j q s => match j, q, s with
    | .inl (.inl j), q, (v, c, hist, r, ()) =>
      if c && m == .active then pure (reply dflt r j, (v, c, hist, none, ()))
      else do
        let (a, v') ← h j q v
        pure (a, (v', c, hist ++ [⟨j, q, a⟩], r, ()))
    | .inl (.inr ()), (), (v, _, hist, r, ()) => pure ((), (v, true, hist, r, ()))
    | .inr (.inl .leak), (), s@(v, c, hist, _, ()) => pure (if c then some (v, hist) else none, s)
    | .inr (.inl (.inside j)), q, s@(_, c, _, _, ()) =>
      if c && m == .active then do
        let a ← Eff.query j q
        pure (some a, s)
      else pure (none, s)
    | .inr (.inr j), a, (v, c, hist, _, ()) => pure ((), (v, c, hist, some ⟨j, a⟩, ()))

/-- It starts as the party does, nothing programmed. -/
def programmedInit (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    Eff (CIface.empty (C := C)) (Vals (corruptState Ts O ++ [RegTy.of (Reply O)])) := do
  let v ← init
  pure (v, false, [], none, ())

/-- **The ideal world's face at a party, programmed**: as `watched`, but once the party is actively
corrupted its questions get the answers the simulator programmed. -/
def CIface.watchedProgrammed (O : CIface C) [DecidableEq O.Port] [CanHold C (Reply O)]
    [CanHold C (List (Event O))] (m : Mode) (dflt : ∀ j, O.A j) (seen : Bool) :
    CIface.Handler O ((O.sum CIface.corruption).sum (O.watch.sum O.program))
      (watchState O ++ [RegTy.of (Reply O)]) :=
  fun j q s => match j, q, s with
    | .inl (.inl j), q, (c, hist, r, ()) =>
      if c && m == .active then pure (reply dflt r j, (c, hist, none, ()))
      else do
        let a ← Eff.query j q
        pure (a, (c, hist ++ [⟨j, q, a⟩], r, ()))
    | .inl (.inr ()), (), (_, hist, r, ()) => pure ((), (true, hist, r, ()))
    | .inr (.inl .leak), (), s@(c, hist, _, ()) => pure (if seen || c then hist else [], s)
    | .inr (.inl (.inside j)), q, s@(c, _, _, ()) =>
      if c && m == .active then do
        let a ← Eff.query j q
        pure (some a, s)
      else pure (none, s)
    | .inr (.inr j), a, (c, hist, _, ()) => pure ((), (c, hist, some ⟨j, a⟩, ()))

/-! ## Between the readings -/

/-- **`κ`**: the programmed reading, from the default one. It keeps the programmed answer and
whether the party is corrupted; once it is actively, `κ` answers the party's questions. -/
def takeover (m : Mode) (dflt : ∀ j, O.A j) :
    CIface.Handler ((O.sum CIface.corruption).sum A) ((O.sum CIface.corruption).sum (A.sum O.program))
      [RegTy.of (Reply O), RegTy.of (C := C) Bool] :=
  fun j q s => match j, q, s with
    | .inl (.inl j), q, (r, c, ()) =>
      if c && m == .active then pure (reply dflt r j, (none, c, ()))
      else do
        let a ← Eff.query (I := (O.sum CIface.corruption).sum A) (.inl (.inl j)) q
        pure (a, (r, c, ()))
    | .inl (.inr ()), (), (r, _, ()) => do
      let _ ← Eff.query (I := (O.sum CIface.corruption).sum A) (.inl (.inr ())) ()
      pure ((), (r, true, ()))
    | .inr (.inl k), q, s => do
      let a ← Eff.query (I := (O.sum CIface.corruption).sum A) (.inr k) q
      pure (a, s)
    | .inr (.inr j), a, (_, c, ()) => pure ((), (some ⟨j, a⟩, c, ()))

/-- `κ` starts with nothing programmed, nobody corrupted. -/
def takeoverInit : Eff (CIface.empty (C := C)) (Vals [RegTy.of (Reply O), RegTy.of (C := C) Bool]) :=
  pure (none, false, ())

/-- **`hide`**: the default reading, from the programmed one. It forgets the `Program` port. -/
def hide : CIface.Handler ((O.sum CIface.corruption).sum (A.sum O.program))
    ((O.sum CIface.corruption).sum A) [] :=
  fun j q s => match j with
    | .inl j => do
      let a ← Eff.query (I := (O.sum CIface.corruption).sum (A.sum O.program)) (.inl j) q
      pure (a, s)
    | .inr k => do
      let a ← Eff.query (I := (O.sum CIface.corruption).sum (A.sum O.program)) (.inr (.inl k)) q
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
      CIface.watched, takeover, hide, Eff.query, Eff.interp]))

/-- **The programmed reading is the default one, with `κ` on the outside.** -/
theorem programmed_equiv (m : Mode) (dflt : ∀ j, O.A j) (h : CIface.Handler I O Ts)
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    (h.programmed m dflt).conv (programmedInit init) ≈
      ((h.corruptible m dflt).conv (corruptInit init)).comp ((takeover m dflt).conv takeoverInit) := by
  refine CIface.Handler.equiv_comp _ _ _ _ _ _
    (fun ⟨v, c, hist, r, ()⟩ => ((r, c, ()), (v, c, hist, ())))
    (by simp [programmedInit, corruptInit, takeoverInit]) ?_
  rintro ((j | ⟨⟩) | (_ | j) | j) q ⟨v, c, hist, r, ⟨⟩⟩
  by_ports

/-- **The default reading is the programmed one, with `hide` on the outside.** -/
theorem corruptible_equiv (m : Mode) (dflt : ∀ j, O.A j) (h : CIface.Handler I O Ts)
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    (h.corruptible m dflt).conv (corruptInit init) ≈
      ((h.programmed m dflt).conv (programmedInit init)).comp ((hide (A := CIface.adv I O (Vals Ts))).conv (pure PUnit.unit)) := by
  refine CIface.Handler.equiv_comp _ _ _ _ _ _
    (fun ⟨v, c, hist, ()⟩ => (⟨⟩, (v, c, hist, none, ())))
    (by simp [programmedInit, corruptInit]) ?_
  rintro ((j | ⟨⟩) | _ | j) q ⟨v, c, hist, ⟨⟩⟩
  by_ports

/-- **The ideal world's face, programmed, is the default one with `κ` on the outside.** -/
theorem watchedProgrammed_equiv (m : Mode) (dflt : ∀ j, O.A j) (seen : Bool) :
    (O.watchedProgrammed m dflt seen).conv (pure (false, [], none, ())) ≈
      ((O.watched m dflt seen).conv (pure (false, [], ()))).comp
        ((takeover m dflt).conv takeoverInit) := by
  refine CIface.Handler.equiv_comp _ _ _ _ _ _ (fun ⟨c, hist, r, ()⟩ => ((r, c, ()), (c, hist, ())))
    (by simp [takeoverInit]) ?_
  rintro ((j | ⟨⟩) | (_ | j) | j) q ⟨c, hist, r, ⟨⟩⟩
  by_ports

/-- **The ideal world's face is the programmed one, with `hide` on the outside.** -/
theorem watched_equiv (m : Mode) (dflt : ∀ j, O.A j) (seen : Bool) :
    (O.watched m dflt seen).conv (pure (false, [], ())) ≈
      ((O.watchedProgrammed m dflt seen).conv (pure (false, [], none, ()))).comp
        ((hide (A := O.watch)).conv (pure PUnit.unit)) := by
  refine CIface.Handler.equiv_comp _ _ _ _ _ _ (fun ⟨c, hist, ()⟩ => (⟨⟩, (c, hist, none, ())))
    (by simp) ?_
  rintro ((j | ⟨⟩) | _ | j) q ⟨c, hist, ⟨⟩⟩
  by_ports

end ACLang
