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
(`../ac-core/AGENTS.md`, rule 0). Every change to ac-core needs the user's approval.

## Constraints (do not relitigate)

- **One notion of security, ac-core's.** Every theorem ac-lang declares or a user reads as "secure"
  concludes an ac-core ε-2-cell statement (`AC.Secure`, `AC.Available`, `AC.ConstructsAgainst`,
  `AC.AdvConstructsAgainst`, `AC.UCAdaptiveConstructs`, or the special cases `AC.Constructs`,
  `AC.AdvConstructs`) against a class of distinguishers. Errors may be computed with and bounded; a
  bound on an error is not a security statement (`ErrBound` is arithmetic). Every security
  statement ac-lang declares is checked to be the core's (`checkSecurity`); discharges must conclude
  `AC.Secure` (`plans/security-is-core.md`, landed 2026-10-23).
- **Proof time over compile time** (rule 0's performance, applied here). No precompiles; a thin elaborator, meaning in `Target`. Generated
  definitions are sealed (irreducible after their command); proofs must not unfold them to morphisms.
- **Terse, literate code**; LOC matters. Module headers carry the prose; one manual (in ac-lang); model
  packages document only their model's meaning.
- **No VS Code extension.** The infoview (panels, folds) and Lean's own navigation are the editor.
- Reports (`#budget`, `#leakage`, `#strength`) are outputs, never checks: they never reject a file.

## Pending in ac-lang

**From ac-otp: proving a claim** (2026-10-22; `../ac-otp/AGENTS.md`, findings L1–L4, K3). The
pad's spec is 90 lines against 230 by hand and elaborated as written, but no claim of the language
has ever been proved, and the first proof on generated systems (one simulation of the pad, in
`../ac-otp/ACOtp/Lang.lean`) cost 114k heartbeats against 7.3k for the same step by hand. A language
whose claims cannot be proved as cheaply as the hand-written ones is not doing its job, so these
tasks come before new features. *Their order against `plans/security-is-core.md` is the user's to
decide.*

- [ ] **1. Prove the pad's claim end to end** (L3): `otp_secure.statement` in ac-otp, from the
  generated systems. Blocked on ac-classical's converter reading (`../ac-classical/AGENTS.md`, K3;
  prototyped in ac-otp). Tasks 2–5 are what made the first simulation expensive; do them first or
  alongside.
  - *Done when:* `otp_secure.statement` is proved in `../ac-otp/ACOtp/Lang.lean` with the standard
    axioms, and its cost is within a small factor of the hand proof (`../ac-otp/ACOtp/Secure.lean`,
    ~27k heartbeats for its three simulations), recorded both ways.
- [ ] **2. Make `CIface.Handler.res` reducible** (L4), as `Handler.conv` is. As a plain `def`, a
  generated resource's `State` is opaque at `simp`'s transparency, so morphisms typed through it
  silently fail to match; Lean refuses `attribute [local reducible]` on it from outside, and ac-otp
  goes through a reducible copy (`resR`).
  - *Done when:* ac-otp drops `resR`, `./build.sh test` and `../ac-core/scripts/stack.sh` are green,
    timings before and after recorded.
- [ ] **3. Relays whose ports reduce** (L4). Generated relays use `CIface.sumRelabel` (`f := id`, a
  plain `def`) and the protocol's regrouping relabellings, written as structure literals. Their port
  maps do not reduce for `simp`; rewriting them with a `simp` lemma changes the types but not the
  `hIn`/`hOut` proofs, leaving ill-typed terms (`dsimp` is needed), and their `eqToHom`s are between
  objects equal but not syntactically (ac-otp's `eqToHom_det`).
  - *Do:* make the relabellings reducible with port equations that hold by `rfl` at reducible
    transparency, or build them from ac-core's named relabellings once ac-core's task 2 gives those
    port equations.
  - *Done when:* ac-otp's `sumRelabel_f`, `dsimp` passes and `eqToHom_det` are not needed.
- [ ] **4. Unsealing, in one line** (L4). One simulation needed seven generated names unsealed,
  found by trial and error. Sealing stays (proof time); add a way to unseal everything one command
  generated (e.g. `unseal_spec otp_secure`), and list the generated names on the panel.
  - *Done when:* ac-otp's `unseal` lines are one per declaration used.
- [ ] **5. Small frictions** (L2, L4).
  - `blocking` does not read off its resource's instances, as other commands do: `KEY K` draws
    uniformly, and `blocking quiet (K : Type) for E of KEY K := skip` fails on `Fintype K`. A resource
    with no adversarial face could get its `skip` blocker without a declaration.
  - With `ACLang` imported, instance search for `IsEmpty CIface.empty.iface.Port`, even for
    `IsEmpty PEmpty`, times out; find the looping instance.
  - With ac-classical: `simp` lemmas about `PMF` miss on values typed by register carriers
    (`(reg KlPMF Bool).carrier`) and need `erw`. Check whether the register instance chain from
    `CanHold` is the cause.
  - *Done when:* ac-otp's `quiet` needs no hand-written instances, its hand-written `IsEmpty`
    instance and its `erw`s are gone.

- **`plans/security-is-core.md`**: landed except subtask 7 (R2, steps proved only against a cost
  model's classes), deferred until an example needs it, with a syntax question for the user.
- **`plans/vcvio-cost.md`**: the classical cost model from VCVio (mostly in ac-classical).
- **Per-port query budgets.** `queries` counts one total; bounds such as `q_H`, `q_S` need a budget per
  port (`Budget := Port → ℕ` or similar) and per-port `AsksPer` certificates.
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
  VCVio advantages, as old `AC_Schnorr`'s `security_dlog`), concluding
  `∀ b, AC.Secure (M.cls b) X (Converter.id _) Y (Converter.id _) (fun _ => f b)`.
- **Quantum (ac-quantum):** no `Eff`, so no automatic `AsksPer` certificates; it must supply its own
  certificates or overhead facts for quantum converters. Leakage reports are weaker with quantum
  data (entanglement is invisible to dataflow); document rather than fix.

## Pending elsewhere

- **ac-classical:** VCVio as a dependency, the denotation bridge, its cost models:
  `plans/vcvio-cost.md`.
- **ac-otp:** the example driving the stack; its findings land in the `AGENTS.md` they concern.
  Phase 5 (the pad's claim in the language): one simulation proved, at 15 times the hand cost (above).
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
