/-
# The cost of distinguishing: the hook for concrete security

A claim's error is a function of the distinguisher: `ε D` bounds how well `D` tells the real world
from the ideal one. A pipeline composes errors exactly, as a sum of each step's error at a
distinguisher with what came before absorbed into it, `Σ εᵢ (αᵢ D)`. Turning that into a number —
"`2^-n` for a key of length `n`, against adversaries running for `t` steps" — needs three things,
and the core deliberately provides none of them:

* **a cost model** `M`: what a distinguisher spends (`M.Budget`: time, queries, …), and which
  distinguishers stay within a budget. Those within `b` are **a class of distinguishers in the
  core's sense**, `M.cls b`, so a claim restricted to them is an ac-core statement:
  `ConstructsAgainst (M.cls b) (M.cls b) …`;
* **overheads**: absorbing a converter `α` into a distinguisher within `b` gives one within `t b`
  (`Overhead M α t`). This is exactly the closure hypothesis of the core's composition theorems
  (`Overhead.mem`). A reduction running each of `D`'s queries through `k` of its own costs `k * q`
  queries;
* **bounds** on the assumptions, as ac-core statements: `∀ b, Secure (M.cls b) X id Y id (fun _ => f b)`.

**There is one notion of security, the core's.** `ErrBound M ε f`, "`ε D ≤ f b` within `b`", is a
bound on an error, the arithmetic by which a claim's errors are bounded term by term
(`ACLang.Target.Cost.Basic`); it is never itself a security statement. ac-lang owns this algebra
and its display (`#strength`); a model package owns its cost models and its bounds. Time cannot be
defined here: the morphisms a program is glued from are semantic, and carry no cost. Cost is a
property of how a distinguisher is written, which a model package's program language supplies.
Queries can be counted in every model (`ACLang.Target.Cost.Queries`); in the trivial model every
distinguisher is within the one budget, and bounds are uniform.
-/
import AC.Security.Defs

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]

/-- **A cost model**: what a distinguisher may spend, and which distinguishers stay within a
budget. A larger budget admits more. -/
structure CostModel (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [Model C] where
  /-- What a distinguisher may spend. -/
  Budget : Type
  [order : Preorder Budget]
  /-- Whether a distinguisher stays within a budget. -/
  Within : ∀ {P : Interface C}, Distinguisher P → Budget → Prop
  mono : ∀ {P : Interface C} {D : Distinguisher P} {b b' : Budget}, b ≤ b' → Within D b → Within D b'

attribute [instance] CostModel.order

variable (M : CostModel C) {P Q : Interface C}

/-- **The distinguishers within budget `b`**: a class of distinguishers, as the core's security
statements take one. -/
def CostModel.cls (b : M.Budget) : Set (Distinguisher P) := {D | M.Within D b}

/-- **Absorbing `α` costs `t`**: a distinguisher within `b`, with `α` absorbed, is within `t b` —
the closure of the classes under absorbing `α` that the core's `seq` and `par` assume. -/
def Overhead (α : Converter P Q) (t : M.Budget → M.Budget) : Prop :=
  ∀ (D : Distinguisher Q) b, D ∈ M.cls b → α.comp D ∈ M.cls (t b)

/-- **A bound on an error** within the budgets of `M`: no distinguisher within `b` makes `ε` exceed
`f b`. Arithmetic on errors, not a security statement: a claim's errors are bounded by it, and the
claim restricted to `M.cls b` is the statement. -/
def ErrBound (ε : Err P) (f : M.Budget → ℝ) : Prop :=
  ∀ b, ∀ D ∈ M.cls (P := P) b, ε D ≤ f b

/-- The trivial cost model: one budget, which every distinguisher is within. Its bounds are uniform
in the distinguisher. -/
def CostModel.trivial : CostModel C where
  Budget := Unit
  Within _ _ := True
  mono _ _ := True.intro

variable {M} in
/-- An overhead, as the closure hypothesis of `ConstructsAgainst.seq`/`par`. -/
theorem Overhead.mem {α : Converter P Q} {t : M.Budget → M.Budget} (h : Overhead M α t)
    {D : Distinguisher Q} {b : M.Budget} (hD : D ∈ M.cls b) : α.comp D ∈ M.cls (t b) :=
  h D b hD

/-- The bound on `n` copies: the copy's bound, at the overheads of the hybrid steps. -/
def powBound {B : Type} (f : B → ℝ) (t₁ t₂ : ℕ → B → B) : ℕ → B → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun b => f (t₁ n b) + powBound f t₁ t₂ n (t₂ n b)

end ACLang
