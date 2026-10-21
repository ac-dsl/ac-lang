/-
# Active corruption, justified: the definitions

In HLM an actively corrupted party is the adversary's: what the environment asks there is forwarded
to the adversary, and the adversary answers. In call-return the distinguisher is environment and
adversary at once, and a resource cannot call it back. So the language answers such questions with
`default` (`ACLang.Adaptive.Corrupt`), and the distinguisher, which asked, already knows them.

**The objection.** Is `default` too weak? The adversary might want to pick the answer itself,
having first looked around the whole system.

**The programmed reading** gives it exactly that. Its adversary face has, besides the engine's own,
a port `Program j a`: the next question at `j` is answered with `a`. The distinguisher does its
looking around first, then programs the answer, then asks. Between the question and the answer,
nothing else happens in the system. So this is every strategy of the forwarding reading.

`engineP` is the programmed engine; `takeover` (`κ`) is the converter on the party's ports that makes
the default reading the programmed one (`ACLang.Adaptive.Takeover.Basic`).
-/
import ACLang.Adaptive.Corrupt.Defs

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

/-- A programmed answer, if any. -/
abbrev Reply (O : CIface C) := Option ((j : O.Port) × O.A j)

variable {I O Adv : CIface C} [DecidableEq O.Port]

/-- The answer at `j`: the programmed one, if it was programmed for `j`, else `default`. -/
def reply (dflt : ∀ j, O.A j) : Reply O → ∀ j, O.A j
  | some ⟨j', a⟩, j => if h : j' = j then h ▸ a else dflt j
  | none, j => dflt j

@[simp] theorem reply_none (dflt : ∀ j, O.A j) (j : O.Port) : reply dflt none j = dflt j := rfl

variable [CanHold C (Reply O)] {S : Type} [CanHold C S] [CanHold C (List (Event O))]

/-! ## The programmed reading -/

/-- **The engine, programmed**: as `engine` with `default` once actively corrupted, but then the
party's questions get the programmed answers. -/
def engineP (ans : ∀ j, O.Q j → S → Eff I (O.A j × S)) (active : Bool) (dflt : ∀ j, O.A j)
    (below : Eff I Unit) (adv : ∀ a, Adv.Q a → S → Bool → List (Event O) → Eff I (Adv.A a × S)) :
    CIface.Handler I (((O.sum CIface.corruption).sum O.program).sum Adv)
      (engineState S O ++ [RegTy.of (Reply O)]) :=
  fun j q s => match j, q, s with
    | .inl (.inl (.inl j)), q, (v, c, hist, r, ()) =>
      if c && active then pure (reply dflt r j, (v, c, hist, none, ()))
      else do
        let (a, v') ← ans j q v
        pure (a, (v', c, hist ++ [⟨j, q, a⟩], r, ()))
    | .inl (.inl (.inr ())), (), (v, _, hist, r, ()) => do
      below
      pure ((), (v, true, hist, r, ()))
    | .inl (.inr j), a, (v, c, hist, _, ()) => pure ((), (v, c, hist, some ⟨j, a⟩, ()))
    | .inr a, q, (v, c, hist, r, ()) => do
      let (x, v') ← adv a q v c hist
      pure (x, (v', c, hist, r, ()))

/-- It starts as the party does, nothing programmed. -/
def engineInitP (init : Eff (CIface.empty (C := C)) S) :
    Eff (CIface.empty (C := C)) (Vals (engineState S O ++ [RegTy.of (Reply O)])) := do
  let v ← init
  pure (v, false, [], none, ())

variable {Ts : List (RegTy C)} [CanHold C (Vals Ts)]

/-- **A party's engine, programmed.** -/
@[reducible] def CIface.Handler.programmed (active : Bool) (dflt : ∀ j, O.A j) (n : Nat)
    (h : CIface.Handler I O Ts) :=
  engineP (fun j q v => (h j q v).left) active dflt (corruptBelow I n) (leakAdv (O := O) (S := Vals Ts))

/-- **The ideal world's face at a party, programmed.** -/
@[reducible] def CIface.watchedProgrammed (O : CIface C) [DecidableEq O.Port] [CanHold C (Reply O)]
    [CanHold C (List (Event O))] (active : Bool) (dflt : ∀ j, O.A j) (seen : Bool) :=
  engineP (I := O) (S := PUnit) (fun j q _ => (fun a => (a, ())) <$> Eff.query j q) active dflt
    (pure ()) (watchAdv active seen)

/-! ## Between the readings -/

/-- **`κ`**: the programmed reading, from the default one. It keeps the programmed answer and
whether the party is corrupted; once it is actively, `κ` answers the party's questions. -/
def takeover (active : Bool) (dflt : ∀ j, O.A j) :
    CIface.Handler (O.sum CIface.corruption) ((O.sum CIface.corruption).sum O.program)
      [RegTy.of (Reply O), RegTy.of (C := C) Bool] :=
  fun j q s => match j, q, s with
    | .inl (.inl j), q, (r, c, ()) =>
      if c && active then pure (reply dflt r j, (none, c, ()))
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

/-- Nobody attacking, the programming ports are idle. -/
@[reducible] def idleBeside (Pr Z : Interface C) : Converter (Pr ⊕ᵢ Z) Z :=
  ((idle Pr).par (Converter.id Z)).comp (Converter.relay (Relabel.leftUnitor Z))

end ACLang
