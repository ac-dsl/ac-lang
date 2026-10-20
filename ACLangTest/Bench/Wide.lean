/-
# Benchmark: how the two encodings scale with the size of the state

A step that flips the first of `n` classical fields and answers with its old value, proved of both
encodings. The old encoding's cost grows with `n` — it unfolds the state register by register — and
from 8 fields it no longer goes through at the default limits, which is what AC_BB84's proofs ran into
(`maxRecDepth 200000`, `maxHeartbeats 0`). The new one applies one theorem; the rest is a Lean
computation. Measured (heartbeats, 2026-10-20):

| fields | old encoding | new encoding |
|---|---|---|
| 2 | 6611 | 395 |
| 4 | 18893 | 560 |
| 8 | fails: recursion depth (78354 when it gives up) | 974 |
| 16 | fails: recursion depth | 2336 |

The old encoding is kept only where it goes through, as a reference.
-/
import ACLangTest.Bench.Coin

open CategoryTheory MonoidalCategory AC ACLang ACLangTest.KlPMF ACLangTest.Bench.Coin

noncomputable section

namespace ACLangTest.Bench.Wide

namespace W2

/-- 2 classical fields. -/
abbrev Ts : List (RegTy KlPMF) := [RegTy.of Bool, RegTy.of Bool]

/-- The old encoding: read every field, flip the first, write every field back. -/
def oldStep : (ctx [] ⊗ ctx (regs Ts) : KlPMF) ⟶ ctx [reg KlPMF Bool] ⊗ ctx (regs Ts) :=
  ((Prog.precomp (join [] (regs Ts)).hom
    (readAll (P := Interface.empty) [] [] Ts fun (x0, (x1, ())) =>
      Prog.ret ((writeAll [] [] Ts (!x0, (x1, ())) ≫
        intro [] (regs Ts) (Register.point (C := KlPMF) x0)) ≫
        (appendIso [reg KlPMF Bool] (regs Ts)).hom))).eval)

/-- The new encoding. -/
def handler : CIface.Handler CIface.empty O Ts := fun _ _ (x0, (x1, ())) => pure (x0, (!x0, (x1, ())))

/-- As a resource. -/
def res : Resource O.iface := CIface.Handler.res (pure (false, (false, ()))) handler

#count_heartbeats in
example (b0 b1 : Bool) :
    kernel oldStep ((), (b0, (b1, ()))) = PMF.pure ((b0, ()), (!b0, (b1, ()))) := by
  simp [oldStep, join, split, appendIso, writeAll, intro, eval_precomp, PMF.pure_bind]

#count_heartbeats in
example (b0 b1 : Bool) :
    kernel (res.step ()) ((), (b0, (b1, ()))) = PMF.pure (b0, (!b0, (b1, ()))) := by
  refine (kernel_res_step _ handler () () (b0, (b1, ()))).trans ?_
  simp [handler, PMF.pure_bind]
  rfl

end W2

namespace W4

/-- 4 classical fields. -/
abbrev Ts : List (RegTy KlPMF) := [RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool]

/-- The old encoding: read every field, flip the first, write every field back. -/
def oldStep : (ctx [] ⊗ ctx (regs Ts) : KlPMF) ⟶ ctx [reg KlPMF Bool] ⊗ ctx (regs Ts) :=
  ((Prog.precomp (join [] (regs Ts)).hom
    (readAll (P := Interface.empty) [] [] Ts fun (x0, (x1, (x2, (x3, ())))) =>
      Prog.ret ((writeAll [] [] Ts (!x0, (x1, (x2, (x3, ())))) ≫
        intro [] (regs Ts) (Register.point (C := KlPMF) x0)) ≫
        (appendIso [reg KlPMF Bool] (regs Ts)).hom))).eval)

/-- The new encoding. -/
def handler : CIface.Handler CIface.empty O Ts := fun _ _ (x0, (x1, (x2, (x3, ())))) => pure (x0, (!x0, (x1, (x2, (x3, ())))))

/-- As a resource. -/
def res : Resource O.iface := CIface.Handler.res (pure (false, (false, (false, (false, ()))))) handler

#count_heartbeats in
example (b0 b1 b2 b3 : Bool) :
    kernel oldStep ((), (b0, (b1, (b2, (b3, ()))))) = PMF.pure ((b0, ()), (!b0, (b1, (b2, (b3, ()))))) := by
  simp [oldStep, join, split, appendIso, writeAll, intro, eval_precomp, PMF.pure_bind]

#count_heartbeats in
example (b0 b1 b2 b3 : Bool) :
    kernel (res.step ()) ((), (b0, (b1, (b2, (b3, ()))))) = PMF.pure (b0, (!b0, (b1, (b2, (b3, ()))))) := by
  refine (kernel_res_step _ handler () () (b0, (b1, (b2, (b3, ()))))).trans ?_
  simp [handler, PMF.pure_bind]
  rfl

end W4

namespace W8

/-- 8 classical fields. -/
abbrev Ts : List (RegTy KlPMF) := [RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool]

/-- The new encoding. -/
def handler : CIface.Handler CIface.empty O Ts := fun _ _ (x0, (x1, (x2, (x3, (x4, (x5, (x6, (x7, ())))))))) => pure (x0, (!x0, (x1, (x2, (x3, (x4, (x5, (x6, (x7, ())))))))))

/-- As a resource. -/
def res : Resource O.iface := CIface.Handler.res (pure (false, (false, (false, (false, (false, (false, (false, (false, ()))))))))) handler

#count_heartbeats in
example (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    kernel (res.step ()) ((), (b0, (b1, (b2, (b3, (b4, (b5, (b6, (b7, ()))))))))) = PMF.pure (b0, (!b0, (b1, (b2, (b3, (b4, (b5, (b6, (b7, ()))))))))) := by
  refine (kernel_res_step _ handler () () (b0, (b1, (b2, (b3, (b4, (b5, (b6, (b7, ()))))))))).trans ?_
  simp [handler, PMF.pure_bind]
  rfl

end W8

namespace W16

/-- 16 classical fields. -/
abbrev Ts : List (RegTy KlPMF) := [RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool, RegTy.of Bool]

/-- The new encoding. -/
def handler : CIface.Handler CIface.empty O Ts := fun _ _ (x0, (x1, (x2, (x3, (x4, (x5, (x6, (x7, (x8, (x9, (x10, (x11, (x12, (x13, (x14, (x15, ())))))))))))))))) => pure (x0, (!x0, (x1, (x2, (x3, (x4, (x5, (x6, (x7, (x8, (x9, (x10, (x11, (x12, (x13, (x14, (x15, ())))))))))))))))))

/-- As a resource. -/
def res : Resource O.iface := CIface.Handler.res (pure (false, (false, (false, (false, (false, (false, (false, (false, (false, (false, (false, (false, (false, (false, (false, (false, ()))))))))))))))))) handler

#count_heartbeats in
example (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool) :
    kernel (res.step ()) ((), (b0, (b1, (b2, (b3, (b4, (b5, (b6, (b7, (b8, (b9, (b10, (b11, (b12, (b13, (b14, (b15, ()))))))))))))))))) = PMF.pure (b0, (!b0, (b1, (b2, (b3, (b4, (b5, (b6, (b7, (b8, (b9, (b10, (b11, (b12, (b13, (b14, (b15, ()))))))))))))))))) := by
  refine (kernel_res_step _ handler () () (b0, (b1, (b2, (b3, (b4, (b5, (b6, (b7, (b8, (b9, (b10, (b11, (b12, (b13, (b14, (b15, ()))))))))))))))))).trans ?_
  simp [handler, PMF.pure_bind]
  rfl

end W16

end ACLangTest.Bench.Wide
