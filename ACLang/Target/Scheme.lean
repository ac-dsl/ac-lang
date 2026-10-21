/-
# Algorithms of a scheme

A scheme's algorithms are Lean functions. One that flips coins returns classical code that asks
nothing, `Eff CIface.empty T`; one that may also ask a hash, code asking the one port of
`CIface.oracle D R`. A handler runs such an algorithm with its questions answered one of two ways
(`x <- alg args using t`):

* `Eff.lazy`: from a table field `t`, drawing the answer to a question not asked before — the
  random oracle, kept in the handler's state;
* `Eff.route`: by asking a component below, `t`, which is then the random oracle.
-/
import ACLang.Target.Eff.Defs
import ACLang.Expr

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- **A hash, as a port**: questions in `D`, answers in `R`. -/
@[reducible] def CIface.oracle (D R : Type) [CanHold C D] [CanHold C R] : CIface C where
  Port := Unit
  Q _ := D
  A _ := R

namespace Eff

variable {I : CIface C} {D R α : Type} [CanHold C D] [CanHold C R]

/-- An algorithm, its hash questions answered by `o`. -/
def route (o : D → Eff I R) : Eff (CIface.oracle (C := C) D R) α → Eff I α
  | pure a => pure a
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k => .draw X fun x => route o (k x)
  | ask _ d k => o d >>= fun r => route o (k r)

/-- An algorithm, its hash questions answered from the table `m`: a question not asked before is
answered by a uniform draw, kept. -/
def lazy [DecidableEq D] [Fintype R] [Nonempty R] :
    Eff (CIface.oracle (C := C) D R) α → AcSpec.Map D R → Eff I (α × AcSpec.Map D R)
  | pure a, m => pure (a, m)
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k, m => .draw X fun x => lazy (k x) m
  | ask _ d k, m => match m d with
    | some r => lazy (k r) m
    | none => .draw R fun r => lazy (k r) (m.insert d r)

end Eff

end ACLang
