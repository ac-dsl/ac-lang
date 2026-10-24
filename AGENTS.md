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

**From ac-otp: proving a claim** (2026-10-22; `../ac-otp/AGENTS.md`, findings L1–L4, K3). Tasks
1–5 landed 2026-10-23 (Claude; ac-lang `2340d93`, `727ce4f`; ac-classical `623e955`; ac-otp, see
its `AGENTS.md`).

- [x] **1. The pad's claim, proved end to end**: `otp_secure_holds : otp_secure.statement G` in
  `../ac-otp/ACOtp/Lang.lean`, from the generated systems, standard axioms only. *The method* (it is
  what makes generated proofs tractable): each generated component is shown `≈` a flat one on the
  same faces, written as hand components are (`KEY_equiv`, `enc_equiv`, …), each simulation
  computing *one* component's steps; the worlds, rewritten by congruence of `≈` (`Converter.q_eq_q`),
  are then related as in the hand proof. Computing a whole generated world's step with `simp` fails
  (see the findings below). *Cost*, `#count_heartbeats`: components KEY 9.5k, AUT 18.0k, SEC 18.0k,
  enc 4.8k, dec 5.0k, simulator 14.1k; coupling 30.3k (hand 22.7k), bookkeeping 27.3k, congruences
  1.5k, simulator against blocking 16.7k (hand 2.7k): **~145k in all, against ~30k by hand, ~5×**.
  The file elaborates in ~11 s.
- [x] **2. `CIface.Handler.res` is reducible**, as `Handler.conv` is; ac-otp's `resR` is gone.
- [x] **3. Relays whose ports reduce**: `CIface.sumRelabel(')` are reducible; ac-otp's
  `sumRelabel_f`, `dsimp` passes and `eqToHom_det` are gone. Literal relabellings (the protocol's
  regroupings) reduce with `Relabel.mk_f'` (`(Relabel.mk f _ _).f = f`, ac-otp `Lang.lean`).
- [x] **4. `unseal_spec N … in`** unseals all that the declarations `N …` generated; panels list
  it under "sealed". ac-otp's `unseal` lines are one per declaration.
- [x] **5. Frictions.** `blocking` takes its resource's instances; a resource with no adversarial
  face gets `N.skip`, generated (ac-otp's `quiet` is gone). The `IsEmpty` timeout was ac-lang's own
  instances on `CIface.empty`/`QIface.empty`, keyed at `IsEmpty PEmpty` with the model left for
  instance search to guess; removed (Mathlib's is found). No `erw` was needed in the new proof; the
  register-carrier misses were not investigated further (likely the type-index issue below).

**Findings while proving it** (2026-10-23), for whoever makes generated proofs cheaper:
- *`simp` cannot compute a composite generated world's step.* With `proj := false` (as `ac_unfold`
  needs, so that answers stay folded for `eval_subst`/`run_subst`), lemmas about projections of
  reducible structures (`parR_answer_inl`, `res_step`, …) are keyed in the discrimination tree by
  their reduced form and miss; with `proj := true`, `simp`'s `dsimp` pass reduces the answers to
  lambdas first and `run_subst` no longer applies. `rw` works where `simp` does not, but not under
  binders. Deep composites also hit `maxRecDepth`, which `first`/`repeat` report as "no progress".
- *Lemmas with a type index that is a projection miss generated code*: `runE_query` (result type
  `I.A i`) does not match `show Eff _ G from Eff.query …`; ac-classical's `runE_ask` (result type
  free) does.
- `rintro ⟨⟩` does not split a generated port (`SEC.A.Tag`); `cases` does, and `split_port j`
  (ac-helpers) splits it to its tags. `case inr` also matches `inl.inr`.
- With `open AcSpec`, Lean's `for` in `run_tac`/meta code broke: the culprit was membership, not the
  `for` statement (fixed, below).

**Since then: `plans/fast-proofs.md`** (landed 2026-10-24, Claude). The flat copies are gone: the
pad's claim is `by_coupling` (ac-classical) and its three equations, **45.4k heartbeats** (hand ~42k,
was 133.5k; the plan's ≤ 30k target missed), standard axioms, no unsealing; a pipeline reuses it
verbatim. Worlds are fused by `fuse_q` (ac-helpers), couplings are ac-classical's. Findings:
- *Lemma names quoted in a tactic macro cost.* ac-classical's `fused_simp`, its list quoted in the
  macro, cost the pad 13k heartbeats more than the same list written in place; built from full names
  (`mkIdent ``n`) it costs the same. `fuse_q`, `couple` and `ac_unfold` now build theirs so (2% on the
  hand proofs). Do the same in any new tactic.
- *`rw` keyed on a common head tries every instance*: rewriting one whiskered piece of a fused line
  unified the pattern with every other whisker (cost growing with the line); aim rewrites at their
  piece (`conv => arg …`), and tidy only the part a step changed.
- *Membership was a bare term parser*, so under `open AcSpec` Lean's `for x in xs` read `x in xs` as
  one (the meta-code trap above). Fixed: membership is read as a condition (`when`, `and`, `or`) or
  parenthesised; specifications are unchanged.

**Pending, from fast-proofs:**
- **Cheaper fused code.** The rest of the pad's cost is defeq checks on the fused handler's ports and
  state types (`Sum.casesOn`, `List.rec` on `Vals (T₂ ++ T₁)`, `Relabel.f`): normalise each
  relabelling to a flat function when fusing; compute each world's ports once for both equation sets.
- **Lazy certificates and folds** (`N.asks` at first use): deferred, compile time only; ac-classical
  uses `N.askCode`.
- **ac-schnorr's claims** (`sig_scheme_secure`, `authenticate_secure`) are left to `by_coupling`
  (`../ac-schnorr/AGENTS.md`): the next tests beyond the pad.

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

**From ac-schnorr** (2026-10-24; `../ac-schnorr/AGENTS.md`, findings F1–F9). The channel's bits
show (`#strength … at`); fixed on the way: `with`-resources on their base's faces (F1), branching
certificates (F4), parametrized discharges and evaluation (F7). Open:
- **F2**: where a `scheme` is in use (or a section variable has a parameter's name), a reference
  supplies a parameter named like it twice (`RO (D R : Type)`, `CHANNEL (M : Type)`, `BOX T`).
- **F3**: `c || c` and `c ^ t` over a *pipeline* claim fail in the generated proof: at `‖` the
  composite blockers do not close by `sysq`; at `^`, `pow_comp` needs the sealed composite blocker
  (`c.zeta`) unfolded. (ac-schnorr's `duplex`, `fleet`.)
- **F6**: generated pipeline proofs take the setting's unused instances (`unusedSectionVars`).
- **F8**: a discharge whose instance argument the claim's context cannot supply is accepted with the
  instance a metavariable; the figure is then silently "not a number". Reject it, or owe it by name.
- **F9** (cosmetic): `bitsOf` rounds the exponent but floors the bits ("2^-79 (78 bits)").
- The `par` overhead (above) costs Schnorr's channel a factor 4 in the budget.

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

- **ac-classical:** the VCVio cost model `vcvQueries` landed (`plans/vcvio-cost.md`, subtasks
  1–7); `../ac-schnorr` is its end-to-end use (subtask 8, with Schnorr instead of the computational
  pad).
- **ac-otp:** the example driving the stack; its findings land in the `AGENTS.md` they concern.
  Phase 5 (the pad's claim in the language): proved, 2026-10-23; by fusion and a coupling since
  2026-10-24, at about the hand proof's cost (above).
- **ac-quantum:** the repo does not exist yet.
- **Packaging:** the `path = "../…"` requires and `packagesDir` lines in the dependents' lakefiles
  become git requires once ac-lang is published. ac-lang keeps a KlPMF test fixture, because
  ac-classical depends on ac-lang (a cycle otherwise); drop it if that ever changes.
- **ac-schnorr:** AC_Schnorr ported (2026-10-24): the channel's bits from theorems; the step claims'
  proofs are pending there.
- **Old repos** (`AC_DSL`, `AC_BB84`, `AC_Schnorr`) are reference material; BB84 is not ported.

## Checking work

`./build.sh test` in ac-lang (tests plus the manual check; `./build.sh doc` regenerates
`doc/lang.md`; it exits non-zero on failure), then `../ac-core/scripts/stack.sh` for everything
downstream. Editor output is frozen with `#guard_msgs` in
`ACLangTest/Lang/Editor.lean`; `#print axioms` on generated theorems should show the standard three.
