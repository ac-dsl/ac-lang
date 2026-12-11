# ac-lang: state, pending work, and what dependents owe

For agents picking up work on the AC stack. Keep it short; update it when an item lands or a decision
is made. The manual is `doc/lang.lit.md`; the history is in git. The working rules for every package
are in `../ac-core/AGENTS.md` (§ Working on the stack); read them first. Plans for other agents are
in `plans/`; the earlier ones were dropped in `89bc91c`, and a `plans/X.md` named below is read with
`git show 89bc91c~1:plans/X.md`.

## The stack

`ac-core` ← `ac-lang` ← `ac-classical` ← `ac-quantum`. ac-lang is the language and one model-generic
elaborator, with `Target` holding the definitions generated code is made of (and the fusion lemmas and
tactics, `Target/Fuse`, from the retired ac-helpers); the model packages give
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

## State

Landed plans (details in `plans/` and git): `security-is-core.md` (2026-10-23; all but R2, below),
`vcvio-cost.md` (2026-10-24; the classical cost model is ac-classical's `vcvQueries`, end to end in
`../ac-schnorr`), `fast-proofs.md` (2026-10-24).

**How a claim is proved** (fast-proofs). `by_coupling κ up to ν [N, …] with x …` (ac-classical) proves a
perfectly secure `c.statement` from the declarations it names: each world is fused into one classical
resource (`fuse_q`, `Target/Fuse`; lemmas proved once, no world's step computed), a coupling relates the
two, its equations are computed port by port, availability comes from `couple_map`; what is left is
the claim's own mathematics. No unsealing; statements are untouched, so pipelines reuse a proof
verbatim. The pad (`../ac-otp/ACOtp/Lang.lean`): **45.4k heartbeats** (hand proof ~42k; the old
flat-copy method 145k), standard axioms; `pipe_secure` reuses it as it is.

**Lessons for anyone writing proof tooling** (measured on the pad):
- Build `simp` lists in tactics from full names (`mkIdent ``n`): a list quoted in a macro cost the pad
  13k heartbeats more.
- `rw` keyed on a common head (a whisker) unifies with every instance in the term: aim it
  (`conv => arg …`).
- `simp` cannot compute a composite generated world's step (`proj := false` lemmas miss in the
  discrimination tree; `proj := true` breaks `run_subst`; deep terms hit `maxRecDepth`, reported by
  `first`/`repeat` as "no progress"): fuse instead.
- Lemmas whose result type is a projection (`runE_query`) miss generated code; state them with the
  type free (`runE_ask`). Generated ports split with `split_port j`, not `rintro ⟨⟩`; `case inr`
  also matches `inl.inr`.

## Pending in ac-lang

**Proofs** (fast-proofs follow-ups; nothing beyond the pad is measured yet):
- **Scaling** (measured 2026-10-31, `plans/cheap-proofs.md`).
  Landed: `split_state` searches each subterm once, `couple_inv` computes the step once, `fuse_q`
  abstracts the nested proofs of its line (24M-node tree -> 270k at 8 keys). What is left: the type-level
  reduction through the nest of `Interface.sum` that a flat `assumes` list builds (`nestR`, `Elab/Claim.lean`):
  a protocol over k resources pays ~k² (8 keys: 258k as 8 resources, 22k as one). No example needs it
  (the pad, `sig_scheme`, `authenticate` assume two); a wide step is cheapest *split* into binary claims
  composed by `‖`/`;` (8 keys: ~38k), or written as one resource. A balanced nest was priced by hand
  (2026-11-02, `plans/cheap-proofs.md` C0): -24% at 8 pieces, -43% at 16, -59% at 32 (64 right-nested does not finish); not worth the elaborator
  change at realistic widths. Full table: `plans/cheap-proofs.md`, C0. Reopen only for worlds of 32+ resources.
- **Footprints** (probe 2026-11-13, `plans/footprints.md`): hybrid handlers that hold only the fields they use.
  Steps with compatible footprints then commute by one generic theorem (T4's four obligations: 0.4–0.9k
  each). Option 3b, generating handlers on their footprint, is recommended over 3a; the user's decision is pending.
- **F17 (fixed 2026-11-12)**: `resource N := B with …` gave a *hybrid* `N` faces of its own (only the classical path aliased `B`'s), so an assumption could not compare a hybrid resource with its variant. `aliasFace` takes the faces' kind; `elabResourceQ` takes `facesOf` (test: `QCHAN'`, `chan_blind`).
- **F16 (fixed 2026-11-03)**: a protocol assuming or building a `resource N := B with …` named `N.A.Tag.C`, which does not
  exist (faces are aliases of `B`'s). `withBaseExt`/`portOwner` (`Elab/View.lean`) send it to `B`'s tags
  (`ACLangTest/Lang/Derived.lean`). Found by ac-classical's `ACClassicalTest/VCVio/Lock.lean`.
- **R2, within budgets** (2026-11-02): the combinators are in (`constructsAgainst_{seq,par,retarget}_within`,
  `plans/security-is-core.md` subtask 7); the claim syntax `within M` and an automatic fold were dropped (2026-11-03: the assumption and
  discharge route does the same; reopen only for a simulator that depends on the budget).
- **Coverage** (probed 2026-11-02; manual §9). Fusion and `by_coupling` handle classical components (stacks,
  `par`, `pair`, relays, simulators against blockers, a stateful ideal blocker by `blocker f`). Pipeline (`;`,
  `‖`, `^`) claims are proved by `c.proof`, not by `by_coupling`; adaptive claims are refused by name
  (`ACClassicalTest/Coupling.lean`). Unsupported or untested: quantum components and hand-written converters in a
  world (`fuse_q` "fold did not finish"; to be probed in `ACLangTest`). Error-`0` claims only;
  computational claims need game hops (ac-schnorr's `sig_scheme_secure`, `authenticate_secure`).
- **Lazy certificates and folds** (`N.asks` at first use): deferred, compile time only; ac-classical
  uses `N.askCode`.

**Security and cost:**
- **R2** (`plans/security-is-core.md` subtask 7): steps proved only against a cost model's classes;
  deferred until an example needs it, with a syntax question for the user.
- **Per-port query budgets**: `queries` counts one total; `q_H`, `q_S` need `Budget := Port → ℕ` (or
  similar) and per-port `AsksPer` certificates (VCVio has `IsPerIndexQueryBound`).
- **Certificates not generated** for converters with `for` loops, scheme algorithms that ask, and
  quantum converters: their cost shows as *owed*.
- **`par` overhead** is `max k 1`-style and coarse (it costs Schnorr's channel a factor 4).
- **`scheme` cost syntax** (`alg : … costs t`), once a time model exists. Bits are a Float display.

**From ac-schnorr** (`../ac-schnorr/AGENTS.md`, open findings):
- **F2 (fixed 2026-11-02)**: a parameter named like a section variable (a `scheme`'s type: `resource
  BOX (M : Type)` under a scheme with a type `M`) was applied twice by `refTo`, which guessed the section
  variables from names. `emit` now records, for each generated constant, which leading arguments are
  section variables (`sectionArgsExt`, told from the declaration's own binders) and `refTo` reads that
  (`ACLangTest/Lang/Names.lean`; ac-schnorr's `CHANNEL (M : Type)` is the real case).
- **F3 (fixed 2026-10-31)**: a pipeline claim's statement spelled its blocker as the steps' expansion,
  so `‖`, `^` and `;` after it could not match `c.zeta`; `elabClaimPipe` now defines `c.zeta` first and
  restates the proof's blocker with it (`congr_block`), as plain claims already had. `(a ‖ b) ; c` and
  `‖`/`^` over a pipeline claim declare (`ACLangTest/Lang/Pipeline.lean`; the 8-key sum as a tree of
  binary claims costs ~38k, `plans/cheap-proofs.md`).
- **F6 (fixed 2026-11-02)**: generated pipeline proofs take the setting's unused instances; the generated
  `theorem c.proof` is now elaborated with `linter.unusedSectionVars` off, so a specification needs no
  `set_option` of its own (ac-schnorr's two are gone).
- **F8 (fixed 2026-11-02)**: a discharge whose instance argument the claim's context cannot supply was set
  aside without a word, leaving an owed bound and "not a number". `#strength` now says which discharge was
  set aside and what it lacked (`note  discharge d not used: the claim provides no instance …`), and a
  discharge that leaves a type or an instance undetermined is rejected the same way
  (`ACLangTest/Lang/Discharge.lean`).
- **F15** (fixed 2026-11-02): `/-- … -/ resource …` (three forms) and `/-- … -/ strength c in M` take a docstring: separate
  syntaxes with `docComment` in front that re-kind the node and run the command's own elaborator
  (`documented`, `ACLangTest/Lang/Docs.lean`), so `stx[i]` indices do not shift.
- **F9** (fixed 2026-11-02): `bitsOf` takes the whole bits of the exponent as printed ("2^-79 (79 bits)").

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
  model, the program language is VCVio (`plans/vcvio-cost.md`): ac-classical's `vcvQueries`
  counts queries only, so a computational assumption has no true numeric bound there; bounds are
  reductions', and figures come from a declared estimate (`@[conjecture]`, display only). The hook
  is `ACLang/Target/Cost/Defs.lean`.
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

- **ac-quantum:** the repo does not exist yet. Its classical part will want ac-classical's coupling
  theorem abstracted over a class of models (`fuse_q` is model-generic already).
- **Packaging:** the `path = "../…"` requires and `packagesDir` lines in the dependents' lakefiles
  become git requires once ac-lang is published. ac-lang keeps a KlPMF test fixture, because
  ac-classical depends on ac-lang (a cycle otherwise); drop it if that ever changes.
- **Examples:** `../ac-otp` (the pad, done) and `../ac-schnorr` (its step claims' proofs pending)
  drive the stack; their findings land in the `AGENTS.md` they concern. Old repos (`AC_DSL`,
  `AC_BB84`, `AC_Schnorr`) are reference material; BB84 is not ported.

## Quantum bodies are `QCode` (2026-11-09)

Bodies that hold quantum data used to be generated as nested `precomp (chain of structure maps) (caseAt …)`
terms: heavy to elaborate (Q2) and opaque to proofs. They are now `ACLang.QCode P Γ Δ α`
(`ACLang/Target/Code.lean`): a deep embedding, indexed by the quantum values held before (`Γ`) and after
(`Δ`), one constructor per statement (`prep`, `op`, `look`, `drop`, `front`, `pair`, `sample`, `askC`,
`askQ`, `done`; `meas` is `op` then `look`), classical values as Lean continuations, like `Eff`.
`QCode.toProg` compiles it once; `QCode.finish`/`finishH` is the closing morphism every body shares;
`toProg_bind` is proved. The generator (`Quantum/Elab/Stmt.lean`) only emits constructors, so every type is
fixed by the constructors' indices (no unification trouble) and a proof rewrites with one equation per
constructor. User-visible syntax and the resulting `Resource`/`Converter` types are unchanged; tests,
`ac-quantum`, `ac-bb84` (T1, BB84's specification) pass unchanged except where a test hand-unfolds a step
(`QCode.toProg`, `QCode.finish` join the simp set). Next, for the proofs: a named combinator for the whole
step (read the question, read the fields, finish) and its β-law, then the hybrid simulation tool
(`../ac-quantum/plans/hybrid-proofs.md`).

## Proof interface of hybrid declarations (2026-11-09)

For proofs about worlds with quantum data (`../ac-quantum/plans/hybrid-proofs.md`):
- the dispatch layer is reducible (`N.res`, the system `N`, hybrid converters); the bodies (`N.handle_*`, `N.init`)
  stay sealed, each with its equation (`N.handle_*_eq`, `N.init_eq`, 2026-11-10), by which a proof opens it to its
  `QCode`. `N.State_eq`, `N.Fields`, `N.QFields` are emitted, and generated types use `N.Fields`/`N.QFields`;
- contexts are joined by the reducible `++ᶜ` (`capp`), not `List.append`, so that generated shapes match lemmas;
- at a hybrid port the classical part is a list of registers, `QIface.Q j : List (RegTy C)`: none for `Unit`,
  one otherwise. Questions and answers are read and written by `readAll`/`writeAll`, like the fields
  (`answerH`, `finishH`, `QCode.askQ`). Classical (`CIface`) ports are unchanged;
- declarations are data: a hybrid resource is `N.hres : HRes I` and `N.res := N.hres.res`; a converter from one
  hybrid face to another, with a handler at every port, is `N.hconv : HConv I J` and `N := N.hconv.conv`
  (`ACLang/Quantum/Hybrid.lean`). General theorems quantify over the data (`Quantum/Fusion.lean`).

**Adapters** (2026-11-10, measured by a probe before adopting, numbers in
`../ac-quantum/plans/benchmarks.md`): a claim's adapter (from what blocks the components to the target's benign
outside) is a relay when each outside question is one component's, of the same types (`genAdapter`), and classical
code otherwise (fan-out, as `post_secure`'s). A relay reads neither question nor answer: in a quantum model reading
would measure them, and availability against it is one converter simulation with no β. The pad went 42.1k -> 41.5k.

## Findings from ac-quantum and ac-bb84 (2026-11-05)

Writing the quantum toys and BB84's specification on the real quantum model (`../ac-quantum`,
`../ac-bb84`) met the following in the hybrid (quantum-data) elaborator. Each has a repro in
`../ac-bb84/ACBB84/Toys/T1.lean` or `../ac-bb84/plans/post_secure.repro.lean.txt`.

- **Q1 (fixed, `ACLang/Quantum/Elab/Stmt.lean`, test in `ACLangTest/Lang/Quantum.lean`)**: a classical
  variable of the body as the argument of an operation (`y <- padOf k x`, `y <- flipIf b x`) failed with
  "Unknown identifier": `genOp` decided whether the operation is a measurement by elaborating the whole
  term outside the body's scope. It now falls back to the function alone. Without this no quantum
  protocol can pick a gate or a basis from a classical value, which is BB84.
- **Q2 (fixed 2026-11-05, test `twoCalls` in `ACLangTest/Lang/Quantum.lean`)**: a call after a classical call
  result, in a handler holding quantum data, generated ill-typed code ("Application type mismatch … `?m`").
  Cause: `listOf` wrote an *empty* context as a bare `[]`, whose element type (the model) was left to
  unification, and `appendIso [] []`/`pairAt [] …` for a hybrid call with no quantum values could not be
  solved. `listOf` now takes the element type (`([] : List M)`). Everything of the old `AC_BB84` simulator
  for the post-processing claim elaborates now.
- **Q5 (open, minor)**: a resource with no `E` face makes the auto-generated `skip` fail
  (`CIface.Handler E`: a `QIface` where a `CIface` is expected); give such a resource an `E` face.
- **Q3 (syntax traps)**: `drop q` after a classical assignment is read as the list operation
  `v drop q` (put `drop` first in the rule); a field moved out with `let q := f` is refilled by
  `fresh <- prep; f := fresh`, not `f <- prep` ("already names data"); `x is some` inside a `requires`
  conjunction does not satisfy S9 for `x value` (use `when x is none: reply …` before reading it); a
  rule named `drop` is a keyword clash; `enc`, `zero` clash with names in scope.
- **Q4 (design)**: faces are matched by *party* name (`converter alice at A`), so a channel Bob sends
  on and Alice reads needs a mirrored resource (`AUTHR`), not the same resource with the other face.

## Checking work

`./build.sh test` in ac-lang (tests plus the manual check; `./build.sh doc` regenerates
`doc/lang.md`; it exits non-zero on failure), then `../ac-core/scripts/stack.sh` for everything
downstream. Editor output is frozen with `#guard_msgs` in
`ACLangTest/Lang/Editor.lean`; `#print axioms` on generated theorems should show the standard three.
Build only through `build.sh` (diagnostics only, at most 80 lines): never raw `lake build`, whose full log floods the context. A one-file check (`lake env lean F.lean`) goes through `2>&1 | head -40`.
