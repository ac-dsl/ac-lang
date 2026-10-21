/-
# Corruptible parties

What a party does once corrupted, after Hirt–Liu-Zhang–Maurer §3: corruption is an input at a
**corruption port** on the honest side; once it has been given, the party "makes accessible the entire
local state at interface A" (passive), and if the corruption is active the adversary "can in addition
take over the inside and outside interfaces". The core leaves this to the protocol
(`AC.Converter.realWorld`); the language writes it once, here, for every party.

**One engine** (`engine`) wraps a party's answers, `ans`, on its state `S`. It keeps whether the party
is corrupted, and a record of what it was asked and answered:

| question | before corruption | after |
|---|---|---|
| the party's own | `ans`, recorded | `afterC` if given (and nothing recorded), else as before |
| `Corrupt` | the party is corrupted, and `below` corrupts it at the resources below it | — |
| the adversary face | `adv`, which sees the state, whether corrupted, and the record | |

Every corruptible thing is an instance:

* **a party, passively corruptible** (`corruptible false`): its adversary face is `Leak`, answered
  by the state and the record once the party is corrupted, `none` before;
* **actively** (`corruptible true`): once corrupted its questions get `default` — in call-return the
  distinguisher is environment and adversary at once, and everything the corrupted party does to the
  rest of the protocol it does through its inside, which the adversary drives.
  `ACLang.Adaptive.Takeover` proves this loses nothing;
* **corrupted in its own way** (`custom`): an adversary face of its own, answering `default` until
  the party is corrupted, and handlers of the specification that then answer there and replace the
  party's own;
* **every resource a party talks to, watched** (`watched`), the ones a protocol assumes as the ones
  it builds: at a party `p`, the simulator for the honest set `X` sees what was asked there when `p`
  is outside `X` (HLM fn. 5) or corrupted, and once `p` is actively corrupted it may ask `p`'s
  questions in `p`'s name (fn. 6). For UC-adaptive security nobody is seen before corruption.
-/
import ACLang.Adaptive.Transparent

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- A question a party was asked, and its answer. -/
abbrev Event (O : CIface C) := (j : O.Port) × O.Q j × O.A j

/-- **The corruption port**: `Corrupt => Corrupted`. -/
@[reducible] def CIface.corruption : CIface C where
  Port := Unit
  Q _ := Unit
  A _ := Unit

/-- The corruption ports of the `n` resources below a party. -/
@[reducible] def CIface.corruptions (n : Nat) : CIface C where
  Port := Fin n
  Q _ := Unit
  A _ := Unit

/-! ## The engine -/

variable {I O Adv : CIface C} {S : Type} [CanHold C S] [CanHold C (List (Event O))]

/-- The state of an engine: the party's own, whether it is corrupted, and its record. -/
abbrev engineState (S : Type) (O : CIface C) [CanHold C S] [CanHold C (List (Event O))] :
    List (RegTy C) :=
  [RegTy.of S, RegTy.of Bool, RegTy.of (List (Event O))]

/-- **The engine**: the party's answers `ans` before corruption, `afterC` once corrupted (if given),
`below` on corruption, and `adv` at its adversary face. -/
def engine (ans : ∀ j, O.Q j → S → Eff I (O.A j × S))
    (afterC : Option (∀ j, O.Q j → S → Eff I (O.A j × S))) (below : Eff I Unit)
    (adv : ∀ a, Adv.Q a → S → Bool → List (Event O) → Eff I (Adv.A a × S)) :
    CIface.Handler I ((O.sum CIface.corruption).sum Adv) (engineState S O) :=
  fun j q s => match j, q, s with
    | .inl (.inl j), q, (v, c, hist, ()) => match c, afterC with
      | true, some f => do
        let (a, v') ← f j q v
        pure (a, (v', c, hist, ()))
      | _, _ => do
        let (a, v') ← ans j q v
        pure (a, (v', c, hist ++ [⟨j, q, a⟩], ()))
    | .inl (.inr ()), (), (v, _, hist, ()) => do
      below
      pure ((), (v, true, hist, ()))
    | .inr a, q, (v, c, hist, ()) => do
      let (r, v') ← adv a q v c hist
      pure (r, (v', c, hist, ()))

/-- An engine starts as the party does: not corrupted, nothing recorded. -/
def engineInit (init : Eff (CIface.empty (C := C)) S) :
    Eff (CIface.empty (C := C)) (Vals (engineState S O)) := do
  let v ← init
  pure (v, false, [], ())

/-! ## The instances -/

/-- Once actively corrupted, a party's questions get `default`, and nothing happens. -/
def activeAns (active : Bool) (dflt : ∀ j, O.A j) : Option (∀ j, O.Q j → S → Eff I (O.A j × S)) :=
  if active then some fun j _ v => pure (dflt j, v) else none

/-- Corrupting the `n` resources below a party. -/
def corruptBelow (I : CIface C) (n : Nat) : Eff (I.sum (CIface.corruptions n)) Unit :=
  (List.finRange n).forM fun w => Eff.query (I := I.sum (CIface.corruptions n)) (.inr w) ()

/-- **A corruptible party's adversary face**: `Leak`. -/
@[reducible] def CIface.leak (O : CIface C) (S : Type) [CanHold C S] [CanHold C (List (Event O))] :
    CIface C where
  Port := Unit
  Q _ := Unit
  A _ := Option (S × List (Event O))

/-- `Leak`: the state and the record once the party is corrupted, `none` before. -/
def leakAdv : ∀ a, (O.leak S).Q a → S → Bool → List (Event O) → Eff I ((O.leak S).A a × S) :=
  fun _ _ v c hist => pure (if c then some (v, hist) else none, v)

variable {Ts : List (RegTy C)} [CanHold C (Vals Ts)]

/-- **A party's engine, corruptible**, actively or not: `n` resources below it. -/
@[reducible] def CIface.Handler.corruptible (active : Bool) (dflt : ∀ j, O.A j) (n : Nat)
    (h : CIface.Handler I O Ts) :=
  engine (fun j q v => (h j q v).left) (activeAns active dflt) (corruptBelow I n)
    (leakAdv (O := O) (S := Vals Ts))

/-- The adversary face of a party, once made corruptible. -/
@[reducible] def CIface.Handler.leakOf (_ : CIface.Handler I O Ts) : CIface C := O.leak (Vals Ts)

/-- **A party's engine, corrupted in its own way**: once corrupted, `hc` answers the party's questions
and `ha` its adversary face `Adv`, which answers `default` before. -/
@[reducible] def CIface.Handler.custom (dA : ∀ a, Adv.A a) (n : Nat) (h hc : CIface.Handler I O Ts)
    (ha : CIface.Handler I Adv Ts) :=
  engine (fun j q v => (h j q v).left) (some fun j q v => (hc j q v).left) (corruptBelow I n)
    fun a q v c _ => if c then (ha a q v).left else pure (dA a, v)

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

/-- The watched face: the record, when the party is `seen` or corrupted; once it is actively
corrupted, its questions asked in its name. -/
def watchAdv (active seen : Bool) :
    ∀ a, (O.watch).Q a → PUnit → Bool → List (Event O) → Eff O ((O.watch).A a × PUnit)
  | .leak, _, _, c, hist => pure (if seen || c then hist else [], ())
  | .inside j, q, _, c, _ =>
    if c && active then (fun a => (some a, ())) <$> Eff.query j q else pure (none, ())

/-- **The ideal resource's face at a party**, as the simulator sees it. Its record is shown when the
party is `seen` — outside the honest set the simulator is for — or corrupted. -/
@[reducible] def CIface.watched (O : CIface C) [CanHold C (List (Event O))] (active : Bool)
    (dflt : ∀ j, O.A j) (seen : Bool) :=
  engine (I := O) (S := PUnit) (fun j q _ => (fun a => (a, ())) <$> Eff.query j q)
    (activeAns active dflt) (pure ()) (watchAdv active seen)

/-! ## Nobody attacking -/

/-- The converter that asks nothing: what blocks an adversary face when nobody attacks. -/
@[reducible] def idle (P : Interface C) : Converter P Interface.empty where
  State := 𝟙_ C
  init := 𝟙 _
  answer j := j.elim

end ACLang
