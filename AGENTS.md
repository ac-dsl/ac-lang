# ac-lang: state, pending work, and what dependents owe

For agents picking up work on the AC stack. Keep it short; update it when an item lands or a decision
is made. The manual is `doc/lang.lit.md`; the history is in git. The working rules for every package
are in `../ac-core/AGENTS.md` (§ Working on the stack); read them first. Plans for other agents are
in `plans/`.

## The stack

`ac-core` ← `ac-lang` ← `ac-helpers`; `ac-classical` and `ac-quantum` depend on `ac-lang` +
`ac-helpers`. ac-lang is the language and one model-generic elaborator, with `Target` holding the
definitions generated code is made of; ac-helpers holds lemmas and tactics; the model packages give
the language its meaning. The priorities are security, then performance, then everything else
(`../ac-core/AGENTS.md`, rule 0). Changes to what ac-core means need the user's agreement.

## Constraints (do not relitigate)

- **One notion of security, ac-core's.** Every theorem ac-lang declares or a user reads as "secure"
  concludes an ac-core ε-2-cell statement (`AC.Secure`, `AC.Available`, `AC.ConstructsAgainst`,
  `AC.AdvConstructsAgainst`, `AC.UCAdaptiveConstructs`, or the special cases `AC.Constructs`,
  `AC.AdvConstructs`) against a class of distinguishers. Errors may be computed with and bounded; a
  bound on an error is not a security statement. Today's
  `Strength`-valued `c.strength` and `@[discharges]` violate this: `plans/security-is-core.md`.
- **Proof time over compile time** (rule 0's performance, applied here). No precompiles; a thin elaborator, meaning in `Target`. Generated
  definitions are sealed (irreducible after their command); proofs must not unfold them to morphisms.
- **Terse, literate code**; LOC matters. Module headers carry the prose; one manual (in ac-lang); model
  packages document only their model's meaning.
- **No VS Code extension.** The infoview (panels, folds) and Lean's own navigation are the editor.
- Reports (`#budget`, `#leakage`, `#strength`) are outputs, never checks: they never reject a file.

## Pending in ac-lang

- **`plans/security-is-core.md`** (first): make the cost layer conclude ac-core statements.
- **`plans/vcvio-cost.md`**: the classical cost model from VCVio (mostly in ac-classical).
- **Per-port query budgets.** `queries` counts one total; bounds such as `q_H`, `q_S` need a budget per
  port (`Budget := Port → ℕ` or similar) and per-port `AsksPer` certificates.
- **Availability bounds.** `#strength` bounds only the security error.
- **Certificates not generated** for converters with `for` loops, for scheme algorithms that ask
  questions, and for quantum converters: their cost shows as *owed*.
- **`par` overhead** is `max k 1`-style and coarse; tighten if a real bound needs it.
- **`scheme` cost syntax** (`alg : … costs t`), once a time model exists (see below).
- Bits are a Float display; an exact form (a `Real.logb` lemma per bound) only if someone asks.

## Requirements on model packages

A model package (ac-classical, ac-quantum, …) must provide:

- **The model:** `Category`, `MonoidalCategory`, `SymmetricCategory`, and `AC.Model` (with
  `AC.Affine`, `AC.Register`, `AC.Accept`) for its category.
- **Classical code**, if it runs any: `ACLang.Classical C` (holdable types, a register for each, and
  an `ACLang.Uniform` draw for each finite one). Model features are gated by these instances, not by
  syntax.
- **A cost model, for computational security**: a `CostModel C` whose `Budget` includes time
  (e.g. time × queries). Time cannot be defined on the model's morphisms, which are semantic. Cost is
  a property of how a distinguisher is *written*: `Within D b` says `D` is `≈` the denotation of a
  program within `b`, so the budget classes are ac-core distinguisher classes. **Not** a costed model
  `X → PMF (Y × Cost)`: its unit is not terminal, so it is not an `AC.Model`. For the classical
  model, the program language is VCVio (`plans/vcvio-cost.md`). The hook is
  `ACLang/Target/Cost/Defs.lean`.
- **Overhead facts** `@[overhead] theorem … : Overhead M α t` for what its cost model cannot read
  structurally: generated converters (`N`, `c.rho`, simulators) and the structural combinators
  (`parL`, `parR`, `relay`, `comp`, `absorbR`/`absorbL`, worlds), as `Queries.lean` does for queries.
- **Assumption bounds** `@[discharges a]` for the computational assumptions it supports (e.g. from
  VCVio advantages, as old `AC_Schnorr`'s `security_dlog`). Today they conclude `Strength M a.eps f`;
  after `plans/security-is-core.md` they conclude an ac-core `AC.Secure` against the budget classes.
- **Quantum (ac-quantum):** no `Eff`, so no automatic `AsksPer` certificates; it must supply its own
  certificates or overhead facts for quantum converters. Leakage reports are weaker with quantum
  data (entanglement is invisible to dataflow); document rather than fix.

## Pending elsewhere

- **ac-classical:** VCVio as a dependency, the denotation bridge, its cost models:
  `plans/vcvio-cost.md`.
- **ac-otp:** the example driving the stack; its findings land in the `AGENTS.md` they concern.
- **ac-quantum:** the repo does not exist yet.
- **Packaging:** the `path = "../…"` requires and `packagesDir` lines in the dependents' lakefiles
  become git requires once ac-lang is published. ac-lang keeps a KlPMF test fixture, because
  ac-classical depends on ac-lang (a cycle otherwise); drop it if that ever changes.
- **Old repos** (`AC_DSL`, `AC_BB84`, `AC_Schnorr`) are reference material; porting BB84 or Schnorr
  onto the stack has not been planned.

## Checking work

`./build.sh test` in ac-lang (tests plus the manual check; `./build.sh doc` regenerates
`doc/lang.md`; it exits non-zero on failure), then `../ac-core/scripts/stack.sh` for everything
downstream. Editor output is frozen with `#guard_msgs` in
`ACLangTest/Lang/Editor.lean`; `#print axioms` on generated theorems should show the standard three.
