/-
# The cost of distinguishing: the hook for concrete security

A claim's error is a function of the distinguisher: `ε D` bounds how well `D` tells the real world
from the ideal one. A pipeline composes errors exactly, as a sum of each step's error at a
distinguisher with what came before absorbed into it, `Σ εᵢ (αᵢ D)`. To turn that into a number —
"`2^-n` for a key of length `n`, against adversaries running for `t` steps" — three things are
needed, and the core deliberately provides none of them:

* **a cost model** `M`: what a distinguisher spends (`M.Budget`: time, queries, …), and which
  distinguishers stay within a budget (`M.Within D b`);
* **overheads**: absorbing a converter `α` into a distinguisher within `b` gives one within `t b`
  (`Overhead M α t`) — a reduction running each of `D`'s queries through `k` of its own costs
  `k * q` queries;
* **bounds** on the assumptions: `Strength M eps f`, `eps D ≤ f b` for every `D` within `b`.

Then the composite's bound is `Σ fᵢ (tᵢ b)`, by the lemmas of `ACLang.Target.Cost.Basic`, proved
once. **ac-lang owns this algebra and its display (`#strength`); a model package owns its cost
models and the bounds.** Time cannot be defined here: the morphisms a program is glued from are
semantic, and carry no cost. A model whose morphisms do carry one supplies it. Queries can be counted
in every model (`ACLang.Target.Cost.Queries`), and the trivial model, where every distinguisher is
within the one budget, makes bounds uniform.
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
  Budget : Type
  [order : Preorder Budget]
  Within : ∀ {P : Interface C}, Distinguisher P → Budget → Prop
  mono : ∀ {P : Interface C} {D : Distinguisher P} {b b' : Budget}, b ≤ b' → Within D b → Within D b'

attribute [instance] CostModel.order

variable (M : CostModel C) {P Q : Interface C}

/-- **Absorbing `α` costs `t`**: a distinguisher within `b`, with `α` absorbed, is within `t b`. -/
def Overhead (α : Converter P Q) (t : M.Budget → M.Budget) : Prop :=
  ∀ (D : Distinguisher Q) b, M.Within D b → M.Within (α.comp D) (t b)

/-- **The strength of an error**: within budget `b`, no distinguisher does better than `f b`. -/
def Strength (ε : Err P) (f : M.Budget → ℝ) : Prop :=
  ∀ b (D : Distinguisher P), M.Within D b → ε D ≤ f b

/-- The trivial cost model: one budget, which every distinguisher is within. Its bounds are uniform
in the distinguisher. -/
def CostModel.trivial : CostModel C where
  Budget := Unit
  Within _ _ := True
  mono _ _ := True.intro

/-- The bound on `n` copies: the copy's bound, at the overheads of the hybrid steps. -/
def powBound {B : Type} (f : B → ℝ) (t₁ t₂ : ℕ → B → B) : ℕ → B → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun b => f (t₁ n b) + powBound f t₁ t₂ n (t₂ n b)

end ACLang
