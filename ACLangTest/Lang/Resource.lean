/-
# Resources elaborate, and mean what they say

Resources written in the language, in the classical model: they elaborate to systems of the core,
and what a step does is read off by one theorem (`kernel_res_step`) and a Lean computation.
-/
import ACLang
import ACLangTest.Model.KlPMFEff

open AcSpec ACLang ACLangTest.KlPMF CategoryTheory MonoidalCategory

noncomputable section

namespace ACLangTest.Resource

model ACLangTest.KlPMF

-- #region coin
resource COIN where
  -- A coin, flipped once, then shown as often as asked.
  interface A : Look => Face Bool
  state face : Bool <-$ uniform Bool
  state shown : Fin 3 := 0
  rule look: on A.Look do
    shown := if shown = 2 then 2 else shown + 1
    reply A.Face face
-- #endregion

resource WIRE (T : Type) where
  -- An insecure wire: Alice puts items on it; Eve reads everything on it and
  -- decides what reaches Bob's inbox.
  interface A : Put T => Done
  interface B : Take => Got (Option T)
  interface E
    Read     => Wire (List T)
    Inject T => Done
  state wire  : List T := []
  state inbox : List T := []
  rule put:    on A.Put x do wire := wire push x
                             reply A.Done
  rule read:   on E.Read do reply E.Wire wire
  rule inject: on E.Inject x do inbox := inbox push x
                                reply E.Done
  rule take:
    on B.Take
    do when inbox is empty: reply B.Got none
       let x := inbox head
       inbox := inbox tail
       reply B.Got (some x)

resource RO (D R : Type) where
  -- A random oracle.
  interface A : Hash D => Value R
  interface E : Hash D => Value R
  state table : Map D R := empty
  rule hash (i in {A, E}):
    on i.Hash x
    do when x not in table: table[x] <-$ uniform R
       reply i.Value table[x]

-- #region with
resource SILENT := WIRE with
  -- A wire Eve cannot write to: her injections go nowhere.
  rule inject: on E.Inject _ do reply E.Done
-- #endregion

unseal SILENT.res WIRE.res in
example : (SILENT.res Nat).State = (WIRE.res Nat).State := rfl

/-- The coin is a system of the core. -/
example : AC.Converter AC.Interface.empty ((COIN.H).iface ⊕ᵢ (COIN.E).iface) := COIN

unseal COIN.res COIN.handler in
/-- Asked from a known state, the coin shows its face, and counts. Generated definitions are
irreducible: looking inside one is said, `unseal`. -/
example (b : Bool) (k : Fin 3) :
    kernel (COIN.res.step (.inl .Look)) ((), (b, (k, ()))) =
      PMF.pure (b, (b, ((if k = 2 then 2 else k + 1), ()))) := by
  refine (kernel_res_step COIN.init COIN.handler (.inl .Look) () (b, (k, ()))).trans ?_
  simp [COIN.handler, PMF.pure_bind]
  rfl

unseal WIRE.res WIRE.handler in
/-- Bob takes the first item of a nonempty inbox. -/
example (w : List Nat) (x : Nat) (xs : List Nat) :
    kernel ((WIRE.res Nat).step (.inl (.inr .Take))) ((), (w, ((x :: xs), ()))) =
      PMF.pure (some x, (w, (xs, ()))) := by
  refine (kernel_res_step (WIRE.init Nat) (WIRE.handler Nat) (.inl (.inr .Take)) () (w, ((x :: xs), ()))).trans ?_
  simp [WIRE.handler, PMF.pure_bind]
  rfl

end ACLangTest.Resource

end
