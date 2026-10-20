/-
# Corruptible parties

What a party does once corrupted, after Hirt–Liu-Zhang–Maurer §3: corruption is an input at a
**corruption port** on the honest side; once it has been given, the party "makes accessible the entire
local state at interface A" (passive), and if the corruption is active the adversary "can in addition
take over the inside and outside interfaces". The core leaves this to the protocol
(`AC.Converter.realWorld`); the language writes it once, here, for every party.

A party is a classical handler; `corruptible` wraps it. Its outside becomes the party's own questions,
then its corruption port, then its adversary face:

| question | before corruption | after |
|---|---|---|
| the party's own | answered by the party, and recorded | passive: the same; active: `default`, and nothing happens (the adversary has the party) |
| `Corrupt` | the party is corrupted | — |
| `Leak` | nothing | the party's state, and everything it was asked and answered |
| `Inside j q` | nothing | active: asked at the party's inside, in its name |

**The ideal world for the honest set `X`** (`watched`): the ideal resource's face at a party `p`,
wrapped likewise. Outside `X` the simulator sees every question asked there and its answer (HLM fn. 5:
the simulator for `X` sees the inputs of parties outside `X`), and so once `p` is corrupted; once `p`
is actively corrupted it may ask `p`'s questions in `p`'s name (fn. 6), and `p`'s own questions are
answered with `default`. For UC-adaptive security nobody is seen before corruption.

In call-return, "the adversary decides" is answering the environment's question with `default`: the
distinguisher is environment and adversary at once, and everything the corrupted party does to the
rest of the protocol it does through its inside, which the adversary drives. `ACLang.Target.Takeover`
proves this loses nothing: letting the adversary program the answers is equivalent, up to a converter
the distinguisher absorbs.
-/
import ACLang.Target.Eff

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

/-- The ports of a corrupted party's adversary face: `Leak`, and its inside. -/
inductive AdvPort (I : Type)
  | leak
  | inside (j : I)

/-- **A corruptible party's adversary face**: `Leak`, answered by the state and the record, and the
party's inside, each answer `none` until the party is (actively) corrupted. -/
@[reducible] def CIface.adv (I O : CIface C) (S : Type) [CanHold C S] [CanHold C (List (Event O))] :
    CIface C where
  Port := AdvPort I.Port
  Q | .leak => Unit | .inside j => I.Q j
  A | .leak => Option (S × List (Event O)) | .inside j => Option (I.A j)
  canQ | .leak => inferInstanceAs (CanHold C Unit) | .inside j => inferInstanceAs (CanHold C (I.Q j))
  canA := fun
    | .leak => inferInstanceAs (CanHold C (Option (S × List (Event O))))
    | .inside j => inferInstanceAs (CanHold C (Option (I.A j)))

variable {I O : CIface C} {Ts : List (RegTy C)}
variable [CanHold C (Vals Ts)] [CanHold C (List (Event O))]

/-- The state of a corruptible party: the party's own, whether it is corrupted, and its record. -/
abbrev corruptState (Ts : List (RegTy C)) (O : CIface C) [CanHold C (Vals Ts)]
    [CanHold C (List (Event O))] : List (RegTy C) :=
  [RegTy.of (Vals Ts), RegTy.of Bool, RegTy.of (List (Event O))]

/-- **A corruptible party**, from the party, and the answers it gives once actively corrupted. -/
def CIface.Handler.corruptible (m : Mode) (dflt : ∀ j, O.A j) (h : CIface.Handler I O Ts) :
    CIface.Handler I ((O.sum CIface.corruption).sum (CIface.adv I O (Vals Ts)))
      (corruptState Ts O) :=
  fun j q s => match j, q, s with
    | .inl (.inl j), q, (v, c, hist, ()) =>
      if c && m == .active then pure (dflt j, (v, c, hist, ()))
      else do
        let (a, v') ← h j q v
        pure (a, (v', c, hist ++ [⟨j, q, a⟩], ()))
    | .inl (.inr ()), (), (v, _, hist, ()) => pure ((), (v, true, hist, ()))
    | .inr .leak, (), s@(v, c, hist, ()) => pure (if c then some (v, hist) else none, s)
    | .inr (.inside j), q, s@(_, c, _, ()) =>
      if c && m == .active then do
        let a ← Eff.query j q
        pure (some a, s)
      else pure (none, s)

/-- The adversary face of a party, once made corruptible. -/
@[reducible] def CIface.Handler.advOf (_ : CIface.Handler I O Ts) : CIface C := CIface.adv I O (Vals Ts)

/-- A corruptible party starts as the party does: not corrupted, nothing recorded. -/
def corruptInit (init : Eff (CIface.empty (C := C)) (Vals Ts)) :
    Eff (CIface.empty (C := C)) (Vals (corruptState Ts O)) := do
  let v ← init
  pure (v, false, [], ())

/-! ## The ideal world, at a party -/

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
