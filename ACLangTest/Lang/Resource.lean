/-
# Resources elaborate, and mean what they say

Resources written in the language elaborate to systems of the core. (What a step does in the
classical model is ac-classical's business, and tested there.)
-/
import ACLang
import ACLangTest.Model.KlPMF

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

/-- A resource declared from another has its faces: the two are compared on one interface. -/
example : SILENT.H Nat = WIRE.H Nat := rfl

assumption silenced : eps_silent := WIRE Nat ~[eps_silent] SILENT Nat

/-- The coin is a system of the core. -/
example : AC.Converter AC.Interface.empty ((COIN.H).iface ⊕ᵢ (COIN.E).iface) := COIN

end ACLangTest.Resource

end
