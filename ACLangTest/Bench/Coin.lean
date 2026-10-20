/-
# Benchmark: one classical resource, two encodings

The coin of the old corpus: flipped once when prepared, then shown as often as asked, counting how
often up to 2. Its step is encoded twice:

* **`Old`**, as AC_DSL's generic back-end generated it: combinators, read and written register by
  register (the term is the one `#generated` printed, on ac-lang's names);
* **`New`**, as a classical handler: a Lean function to `Eff`, compiled once (`CIface.Handler.res`).

The same statement — what the step does, from a known state — is proved of both. The heartbeat
counts are the benchmark; `guard_heartbeats` style budgets pin them (see `#count_heartbeats`).
-/
import ACLangTest.Model.KlPMFEff
import Mathlib.Util.CountHeartbeats

open CategoryTheory MonoidalCategory AC ACLang ACLangTest.KlPMF

noncomputable section

namespace ACLangTest.Bench.Coin

/-- The coin's state: its face, and how often it was shown (up to 2). -/
abbrev Ts : List (RegTy KlPMF) := [RegTy.of Bool, RegTy.of (Fin 3)]

/-- One port: `Look`, answered by the face. -/
abbrev O : CIface KlPMF := { Port := Unit, Q := fun _ => Unit, A := fun _ => Bool }

/-! ## The old encoding -/

/-- The step, as the old back-end generated it: a question with no payload is the unit, the answer
the face, read and written register by register. -/
def oldStep : (ctx [] ⊗ ctx (regs Ts) : KlPMF) ⟶ ctx [reg KlPMF Bool] ⊗ ctx (regs Ts) :=
  ((Prog.precomp (join [] (regs Ts)).hom
    (readAll (P := Interface.empty) [] [] Ts fun (face, (shown, ())) =>
      let shown := if shown = 2 then 2 else shown + 1
      Prog.ret ((writeAll [] [] Ts (face, (shown, ())) ≫
        intro [] (regs Ts) (Register.point (C := KlPMF) face)) ≫
        (appendIso [reg KlPMF Bool] (regs Ts)).hom))).eval)

/-! ## The new encoding -/

/-- The step, as a classical handler: Lean code. -/
def handler : CIface.Handler CIface.empty O Ts := fun _ _ (face, (shown, ())) =>
  pure (face, (face, ((if shown = 2 then 2 else shown + 1), ())))

/-- The coin's preparation: a fair flip, not yet shown. -/
def coinInit : Eff (CIface.empty (C := KlPMF)) (Vals Ts) := do
  let face ← Eff.uniform Bool
  pure (face, ((0 : Fin 3), ()))

/-- The coin, as a classical resource. -/
def coin : Resource O.iface := CIface.Handler.res coinInit handler

/-! ## The same statement, of both -/

#count_heartbeats in
/-- Asked from a known state, the old step shows the face, and counts. -/
example (b : Bool) (k : Fin 3) :
    kernel oldStep ((), (b, (k, ()))) =
      PMF.pure ((b, ()), (b, ((if k = 2 then 2 else k + 1), ()))) := by
  simp [oldStep, join, split, appendIso, writeAll, intro, eval_precomp, PMF.pure_bind]

#count_heartbeats in
/-- Asked from a known state, the new step shows the face, and counts. -/
example (b : Bool) (k : Fin 3) :
    kernel (coin.step ()) ((), (b, (k, ()))) =
      PMF.pure (b, (b, ((if k = 2 then 2 else k + 1), ()))) := by
  refine (kernel_res_step coinInit handler () () (b, (k, ()))).trans ?_
  simp [handler, PMF.pure_bind]
  rfl

#count_heartbeats in
/-- The new coin is prepared by a fair flip. -/
example : kernel coin.init PUnit.unit =
    (PMF.uniformOfFintype Bool).map fun b => (b, ((0 : Fin 3), ())) := by
  unfold coin
  rw [kernel_res_init]
  simp [coinInit, PMF.map_comp, Function.comp_def]
  rfl

end ACLangTest.Bench.Coin
