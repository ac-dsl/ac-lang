/-
# Corruptible parties

What a party does once corrupted, after Hirt–Liu-Zhang–Maurer §3: corruption is an input at a
**corruption port** on the honest side; once it has been given, the party "makes accessible the entire
local state at interface A" (passive), and if the corruption is active the adversary "can in addition
take over the inside and outside interfaces". The core leaves this to the protocol
(`AC.Converter.realWorld`); the language writes it once, here, for every party.

**Every resource a party talks to is watched** (`watched`), the ones a protocol assumes as the ones it
builds: at a party `p`, the simulator for the honest set `X` sees every question asked there and its
answer when `p` is outside `X` (HLM fn. 5) or corrupted, and once `p` is actively corrupted it may ask
`p`'s questions in `p`'s name (fn. 6) while `p`'s own get `default`. For UC-adaptive security nobody
is seen before corruption. So a party's inside is taken over at the resources below it.

**A party's engine** (`corruptible`) wraps the party's classical handler:

| question | before corruption | after |
|---|---|---|
| the party's own | answered by the party, and recorded | passive: the same; active: `default`, and nothing happens (the adversary has the party) |
| `Corrupt` | the party is corrupted, and so is it at every resource below it | — |
| `Leak` | nothing | the party's state, and everything it was asked and answered |

It passes corruptions on and nothing else (`corruptible_transparent`), which is what composing
constructions against adaptive corruption needs.

**A party corrupted in its own way** (`custom`) has, instead of `Leak`, an adversary face of its own,
answering `default` until the party is corrupted; once it is, handlers of the specification answer
there and replace the party's own, on the party's state. It too passes corruptions on and nothing
else (`custom_transparent`).

In call-return, "the adversary decides" is answering the environment's question with `default`: the
distinguisher is environment and adversary at once, and everything the corrupted party does to the
rest of the protocol it does through its inside, which the adversary drives. `ACLang.Adaptive.Takeover`
proves this loses nothing: letting the adversary program the answers is equivalent, up to a converter
the distinguisher absorbs.
-/
import ACLang.Adaptive.Transparent

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- How a party behaves once corrupted. -/
inductive Mode | passive | active
deriving DecidableEq

/-- A question a party was asked, and its answer. -/
abbrev Event (O : CIface C) := (j : O.Port) × O.Q j × O.A j

/-- **The corruption port**: `Corrupt => Corrupted`. -/
@[reducible] def CIface.corruption : CIface C where
  Port := Unit
  Q _ := Unit
  A _ := Unit
  canQ _ := inferInstance
  canA _ := inferInstance

/-- The corruption ports of the `n` resources below a party. -/
@[reducible] def CIface.corruptions (n : Nat) : CIface C where
  Port := Fin n
  Q _ := Unit
  A _ := Unit
  canQ _ := inferInstance
  canA _ := inferInstance

/-- **A corruptible party's adversary face**: `Leak`, answered by the state and the record once the
party is corrupted, `none` before. -/
@[reducible] def CIface.leak (O : CIface C) (S : Type) [CanHold C S] [CanHold C (List (Event O))] :
    CIface C where
  Port := Unit
  Q _ := Unit
  A _ := Option (S × List (Event O))
  canQ _ := inferInstance
  canA _ := inferInstance

variable {I O : CIface C} {Ts : List (RegTy C)}
variable [CanHold C (Vals Ts)] [CanHold C (List (Event O))]

/-- The state of a corruptible party: the party's own, whether it is corrupted, and its record. -/
abbrev corruptState (Ts : List (RegTy C)) (O : CIface C) [CanHold C (Vals Ts)]
    [CanHold C (List (Event O))] : List (RegTy C) :=
  [RegTy.of (Vals Ts), RegTy.of Bool, RegTy.of (List (Event O))]

/-- **A party's engine, corruptible**, from the party, the answers it gives once actively corrupted,
and the number of resources below it. -/
def CIface.Handler.corruptible (m : Mode) (dflt : ∀ j, O.A j) (n : Nat) (h : CIface.Handler I O Ts) :
    CIface.Handler (I.sum (CIface.corruptions n)) ((O.sum CIface.corruption).sum (O.leak (Vals Ts)))
      (corruptState Ts O) :=
  fun j q s => match j, q, s with
    | .inl (.inl j), q, (v, c, hist, ()) =>
      if c && m == .active then pure (dflt j, (v, c, hist, ()))
      else do
        let (a, v') ← (h j q v).left
        pure (a, (v', c, hist ++ [⟨j, q, a⟩], ()))
    | .inl (.inr ()), (), (v, _, hist, ()) => do
      (List.finRange n).forM fun w => Eff.query (I := I.sum (CIface.corruptions n)) (.inr w) ()
      pure ((), (v, true, hist, ()))
    | .inr (), (), s@(v, c, hist, ()) => pure (if c then some (v, hist) else none, s)

/-- The adversary face of a party, once made corruptible. -/
@[reducible] def CIface.Handler.leakOf (_ : CIface.Handler I O Ts) : CIface C := O.leak (Vals Ts)

/-- A corruptible party starts as the party does: not corrupted, nothing recorded. -/
def corruptInit (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    Eff (CIface.empty (C := C)) (Vals (corruptState Ts O)) := do
  let v ← init
  pure (v, false, [], ())

/-- **A party's engine passes corruptions on, and nothing else**: corrupting party `p`, it corrupts
`p` below; any other question corrupts nobody. -/
theorem corruptible_transparent {ι : Type} (p : ι) (m : Mode) (dflt : ∀ j, O.A j) (n : Nat)
    (h : CIface.Handler I O Ts) (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    ((h.corruptible m dflt n).conv (corruptInit init)).Transparent
      (Sum.elim (fun _ => none) fun _ => some p)
      (Sum.elim (Sum.elim (fun _ => none) fun _ => some p) fun _ => none) := by
  refine CIface.Handler.conv_transparent (I := I.sum (CIface.corruptions n))
    (O := (O.sum CIface.corruption).sum (O.leak (Vals Ts))) _ _ _ ?_
  rintro ((j | ⟨⟩) | ⟨⟩) q ⟨v, c, hist, ⟨⟩⟩
  · change O.Q j at q
    simp only [CIface.Handler.corruptible]
    split
    · trivial
    · refine Eff.AsksOnly.bind ?_ fun _ => trivial
      refine Eff.asksOnly_left (C := C) (I := I) (J := CIface.corruptions n) ?_ _
      intro i
      simp [lab]
  · cases q
    refine Eff.AsksOnly.bind (Eff.asksOnly_forM _ fun _ => ⟨?_, fun _ => trivial⟩) fun _ => trivial
    simp [lab]
  · cases q
    trivial

/-! ## Corrupted in its own way -/

/-- The state of a party corrupted in its own way: the party's own, and whether it is corrupted. -/
abbrev customState (Ts : List (RegTy C)) [CanHold C (Vals Ts)] : List (RegTy C) :=
  [RegTy.of (Vals Ts), RegTy.of Bool]

omit [CanHold C (List (Event O))] in
/-- **A party's engine, corrupted in its own way** (`corrupted:` and handlers): before corruption
the party `h` answers, and its adversary face `Adv` answers `default`; once corrupted, `hc`
answers the party's questions and `ha` the adversary's, both on the party's state, asking its
inside. -/
def CIface.Handler.custom {Adv : CIface C} (dA : ∀ a, Adv.A a) (n : Nat) (h hc : CIface.Handler I O Ts)
    (ha : CIface.Handler I Adv Ts) :
    CIface.Handler (I.sum (CIface.corruptions n)) ((O.sum CIface.corruption).sum Adv) (customState Ts) :=
  fun j q s => match j, q, s with
    | .inl (.inl j), q, (v, c, ()) => do
      let (a, v') ← ((if c then hc else h) j q v).left
      pure (a, (v', c, ()))
    | .inl (.inr ()), (), (v, _, ()) => do
      (List.finRange n).forM fun w => Eff.query (I := I.sum (CIface.corruptions n)) (.inr w) ()
      pure ((), (v, true, ()))
    | .inr a, q, s@(v, c, ()) =>
      if c then do
        let (r, v') ← (ha a q v).left
        pure (r, (v', c, ()))
      else pure (dA a, s)

omit [CanHold C (List (Event O))] in
/-- A party corrupted in its own way starts as the party does, not corrupted. -/
def customInit (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    Eff (CIface.empty (C := C)) (Vals (customState Ts)) := do
  let v ← init
  pure (v, false, ())

omit [CanHold C (List (Event O))] in
/-- **A party corrupted in its own way passes corruptions on, and nothing else.** -/
theorem custom_transparent {ι : Type} {Adv : CIface C} (p : ι) (dA : ∀ a, Adv.A a) (n : Nat)
    (h hc : CIface.Handler I O Ts) (ha : CIface.Handler I Adv Ts)
    (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    ((CIface.Handler.custom dA n h hc ha).conv (customInit init)).Transparent
      (Sum.elim (fun _ => none) fun _ => some p)
      (Sum.elim (Sum.elim (fun _ => none) fun _ => some p) fun _ => none) := by
  refine CIface.Handler.conv_transparent (I := I.sum (CIface.corruptions n))
    (O := (O.sum CIface.corruption).sum Adv) _ _ _ ?_
  rintro ((j | ⟨⟩) | a) q ⟨v, c, ⟨⟩⟩
  · refine Eff.AsksOnly.bind ?_ fun _ => trivial
    exact Eff.asksOnly_left (C := C) (I := I) (J := CIface.corruptions n) (fun i => by simp [lab]) _
  · cases q
    refine Eff.AsksOnly.bind (Eff.asksOnly_forM _ fun _ => ⟨?_, fun _ => trivial⟩) fun _ => trivial
    simp [lab]
  · simp only [CIface.Handler.custom]
    split
    · refine Eff.AsksOnly.bind ?_ fun _ => trivial
      exact Eff.asksOnly_left (C := C) (I := I) (J := CIface.corruptions n) (fun i => by simp [lab]) _
    · trivial

/-! ## Watched resources, at a party -/

/-- The ports of a watched face: the record, and the party's questions, asked in its name. -/
inductive AdvPort (I : Type)
  | leak
  | inside (j : I)

/-- The simulator's face at a party of the ideal world: what was asked there, and the party's
questions, asked in its name. -/
@[reducible] def CIface.watch (O : CIface C) [CanHold C (List (Event O))] : CIface C where
  Port := AdvPort O.Port
  Q | .leak => Unit | .inside j => O.Q j
  A | .leak => List (Event O) | .inside j => Option (O.A j)
  canQ | .leak => inferInstanceAs (CanHold C Unit) | .inside j => inferInstanceAs (CanHold C (O.Q j))
  canA := fun
    | .leak => inferInstanceAs (CanHold C (List (Event O)))
    | .inside j => inferInstanceAs (CanHold C (Option (O.A j)))

/-- The state of an ideal party's wrapper: whether it is corrupted, and its record. -/
abbrev watchState (O : CIface C) [CanHold C (List (Event O))] : List (RegTy C) :=
  [RegTy.of Bool, RegTy.of (List (Event O))]

/-- **The ideal resource's face at a party**, as the simulator sees it. Its record is shown when the
party is `seen` — outside the honest set the simulator is for — or corrupted; once actively
corrupted, the simulator may ask the party's questions in its name. -/
def CIface.watched (O : CIface C) [CanHold C (List (Event O))] (m : Mode) (dflt : ∀ j, O.A j)
    (seen : Bool) :
    CIface.Handler O ((O.sum CIface.corruption).sum O.watch) (watchState O) :=
  fun j q s => match j, q, s with
    | .inl (.inl j), q, (c, hist, ()) =>
      if c && m == .active then pure (dflt j, (c, hist, ()))
      else do
        let a ← Eff.query j q
        pure (a, (c, hist ++ [⟨j, q, a⟩], ()))
    | .inl (.inr ()), (), (_, hist, ()) => pure ((), (true, hist, ()))
    | .inr .leak, (), s@(c, hist, ()) => pure (if seen || c then hist else [], s)
    | .inr (.inside j), q, s@(c, _, ()) =>
      if c && m == .active then do
        let a ← Eff.query j q
        pure (some a, s)
      else pure (none, s)

/-! ## Nobody attacking -/

/-- The converter that asks nothing: what blocks an adversary face when nobody attacks. -/
@[reducible] def idle (P : Interface C) : Converter P Interface.empty where
  State := 𝟙_ C
  init := 𝟙 _
  answer j := j.elim

end ACLang
