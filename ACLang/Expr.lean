/-
# Expressions

A specification's expressions are Lean terms, with a few words added so that they read as prose:

| words | mean |
|---|---|
| `xs push x`, `xs length`, `xs at i`, `xs index x`, `xs drop k` | list operations (`at` is `none` past the end) |
| `k in m`, `k not in m` | membership, in a list or a table: a condition (of `when`, `and`, `or`), else `(k in m)` |
| `x is none`, `is some`, `is empty`, `is nonempty` | conditions on options and lists |
| `a and b`, `a or b`, `not a` | conditions combined, `Bool` or decidable `Prop` alike |
| `x value`, `xs head`, `xs tail` | the payload a guard has established (**S9**) |
| `uniform T`, `random T` | a uniform draw; the type of a randomised algorithm returning `T` |
| `Map K V`, `empty` | a table, and the empty one |

`value`, `head` and `tail` never reach Lean on their own: the elaborator rewrites each to what the
guard dominating it established. One that survives — no guard established it — is an **S9** error,
reported at the specification. `uniform` and `random` are read by the elaborator, not expanded here.

Everything is `scoped` in `AcSpec`: a specification says `open AcSpec`, and nothing leaks into
ordinary Lean.
-/
import Lean

open Lean

namespace AcSpec

/-- Membership, for lists and tables. -/
class Contains (C : Type) (K : outParam Type) where
  /-- Is `k` in `c`? -/
  contains : K → C → Bool

instance {K : Type} [DecidableEq K] : Contains (List K) K := ⟨fun k xs => decide (k ∈ xs)⟩

/-- A **table**: a finite map from keys to values, `empty` to start with. -/
def Map (K V : Type) : Type := K → Option V

/-- The empty table. -/
def empty {K V : Type} : Map K V := fun _ => none

/-- The table with `k` mapped to `v`. -/
def Map.insert {K V : Type} [DecidableEq K] (m : Map K V) (k : K) (v : V) : Map K V :=
  fun k' => if k' = k then some v else m k'

instance {K V : Type} : Contains (Map K V) K := ⟨fun k m => (m k).isSome⟩

/-- The `i`-th entry, `none` past the end. -/
abbrev List.at {T : Type} (xs : List T) (i : Nat) : Option T := xs[i]?

/-! ## Draws -/

/-- `uniform T`: a uniform draw from the finite type `T`. -/
scoped syntax:max (name := uniformStx) "uniform " term:max : term

/-- `random T`: a randomised algorithm returning a `T`. -/
scoped syntax:max (name := randomStx) "random " term:max : term

/-! ## Lists -/

/-- `xs push x`: the list `xs` with `x` added at its end. -/
scoped syntax:65 term:65 " push " term:66 : term
macro_rules | `($xs push $x) => `($xs ++ [$x])

/-- `xs length`: the length of the list. -/
scoped syntax:max term:max " length" : term
macro_rules | `($xs length) => `(List.length $xs)

/-- `xs at i`: the element at index `i`. -/
scoped syntax:70 term:70 " at " term:71 : term
macro_rules | `($xs at $i) => `(AcSpec.List.at $xs $i)

/-- `xs index x`: the position of `x` in `xs`. -/
scoped syntax:70 term:70 " index " term:71 : term
macro_rules | `($xs index $x) => `(List.idxOf $x $xs)

/-- `xs drop k`: `xs` without its first `k` elements. -/
scoped syntax:70 term:70 " drop " term:71 : term
macro_rules | `($xs drop $k) => `(List.drop $k $xs)

/-! ## Conditions -/

/-- A membership, `k in m` or `k not in m`: a condition, where conditions are read — a `when`, an
operand of `and` and `or` — or a parenthesised term, `(m in signed)`. Never a bare term: a bare
`k in m` would read Lean's own `for x in xs` as one, wherever `AcSpec` is open. -/
declare_syntax_cat acMem

/-- `k in m`: membership, as a condition. -/
scoped syntax:50 (name := inStx) term:max " in " term:51 : acMem
/-- `k not in m`: non-membership, as a condition. -/
scoped syntax:50 (name := notInStx) term:max " not" " in " term:51 : acMem

/-- `(k in m)`: a membership as a term. -/
scoped syntax (name := inParenStx) "(" term:max " in " term:51 ")" : term
macro_rules | `(($k in $m)) => `(AcSpec.Contains.contains $k $m)

/-- `(k not in m)`: a non-membership as a term. -/
scoped syntax (name := notInParenStx) "(" term:max " not" " in " term:51 ")" : term
macro_rules | `(($k not in $m)) => `(!(AcSpec.Contains.contains $k $m))

/-- A condition, as the term it means: a membership is `Contains.contains`. -/
def condToTerm {m : Type → Type} [Monad m] [MonadQuotation m] (c : Syntax) : m (TSyntax `term) := do
  if c.isOfKind ``inStx then `(AcSpec.Contains.contains $(⟨c[0]!⟩) $(⟨c[2]!⟩))
  else if c.isOfKind ``notInStx then `(!(AcSpec.Contains.contains $(⟨c[0]!⟩) $(⟨c[3]!⟩)))
  else return ⟨c⟩

/-- `x is none`: the option is empty. -/
scoped syntax:50 (name := isNoneStx) term:51 " is" &" none" : term
macro_rules | `($x is none) => `(Option.isNone $x)
/-- `x is some`: the option holds a value. -/
scoped syntax:50 (name := isSomeStx) term:51 " is" &" some" : term
macro_rules | `($x is some) => `(Option.isSome $x)
/-- `x is empty`: the list is empty. -/
scoped syntax:50 (name := isEmptyStx) term:51 " is" &" empty" : term
macro_rules | `($x is empty) => `(List.isEmpty $x)
/-- `x is nonempty`: the list is not empty. -/
scoped syntax:50 (name := isNonemptyStx) term:51 " is" &" nonempty" : term
macro_rules | `($x is nonempty) => `(!(List.isEmpty $x))

/-- A condition as a `Bool`: a `Bool` as it is, a decidable proposition decided. -/
scoped elab "acBool% " t:term : term => do
  let e ← Elab.Term.elabTerm t none
  let ty ← Meta.whnfR (← Meta.inferType e)
  if ty.isConstOf ``Bool then return e
  Elab.Term.elabTerm (← `(decide $t)) (some (mkConst ``Bool))

/-- `a and b`: both conditions hold. -/
scoped syntax:35 (name := andStx) term:36 " and " (atomic(acMem) <|> term:35) : term
/-- `a or b`: one of the conditions holds. -/
scoped syntax:30 (name := orStx) term:31 " or " (atomic(acMem) <|> term:30) : term
/-- `and`, as `&&` of two conditions. -/
@[macro andStx] def expandAnd : Macro := fun stx => do
  `(acBool% $(⟨stx[0]⟩) && acBool% $(← condToTerm stx[2]))
/-- `or`, as `||` of two conditions. -/
@[macro orStx] def expandOr : Macro := fun stx => do
  `(acBool% $(⟨stx[0]⟩) || acBool% $(← condToTerm stx[2]))
/-- `not a`: the condition does not hold. -/
scoped syntax:max (name := notStx) "not " term:max : term
macro_rules | `(not $a) => `(!(acBool% $a))

/-! ## Payloads read without a guard: S9 -/

/-- `x value`: the contents of a `some`; only where a guard established `x is some` (**S9**). -/
scoped syntax:max (name := valueStx) term:max " value" : term
/-- `xs head`: the first element; only where a guard established `xs is nonempty` (**S9**). -/
scoped syntax:max (name := headStx) term:max " head" : term
/-- `xs tail`: all but the first element; only where a guard established `xs is nonempty` (**S9**). -/
scoped syntax:max (name := tailStx) term:max " tail" : term

macro_rules
  | `($x value) => Macro.throwErrorAt x
      s!"S9: `{x.raw.prettyPrint} value` is read where no guard establishes that it is some"
  | `($x head) => Macro.throwErrorAt x
      s!"S9: `{x.raw.prettyPrint} head` is read where no guard establishes that it is nonempty"
  | `($x tail) => Macro.throwErrorAt x
      s!"S9: `{x.raw.prettyPrint} tail` is read where no guard establishes that it is nonempty"

end AcSpec
