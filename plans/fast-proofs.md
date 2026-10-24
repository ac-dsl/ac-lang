# Plan: fast proofs on generated systems

**Status:** started 2026-10-23 (Claude, session budget-leakage-security-api). Mark phases
`[~]`/`[x] (commit)` as they land.

## Context

The pad's claim is now proved from the language's generated systems (ac-otp `otp_secure_holds`),
but at ~145k heartbeats against ~30k for the hand proof. The cost comes from the shape of what the
language generates, which every proof must undo:
- **a relay inside every resource** (`N.res.toConv.comp (relay (sumRelabel H E))`);
- **states as nested register tuples** (`Vals Ts`, read and written register by register; goals
  show `p.2.2.1`);
- **worlds as stacks of compiled programs**, which `simp` cannot compute (discrimination-tree and
  projection problems, recorded in ac-lang `AGENTS.md`), forcing per-component flat copies.

The user asked, devil's advocate, to implement the redesign: generate what a proof wants, prove
once that it means the same, and let users reason on Lean functions with readable state.
**Non-negotiable:** security stays ac-core's (claims unchanged as statements; `checkSecurity`
guard; standard axioms), so claims compose and are reused verbatim. Fusion is a *proof technique*:
never the definition of a protocol (parties stay separate converters, which locality and adaptive
corruption need), never in a statement.

Priorities (ac-core rule 0): security, then proof time, then everything else. **No ac-core change
is planned** (the semireducible-combinators idea is dropped: with fusion, users no longer `simp`
worlds). Each phase is gated by measurement and a green `stack.sh`, and committed on its own.

## Phase 0 — benchmark [x]

Measured 2026-10-23 (`#count_heartbeats in`, default limit 200000):

| proof | by hand (`Secure.lean`, `Compose.lean`) | generated (`Lang.lean`, `aee1a76`) |
|---|---|---|
| components flat | — | KEY 9.5k, AUT 18.0k, SEC 18.0k, enc 4.8k, dec 5.0k, sim 14.1k |
| coupling | `ideal_realF` 22.8k | `idealF_realFG` 30.3k |
| bookkeeping | `realF_real` 16.5k | `realFG_realF` 27.3k |
| availability from security | `simBlockR` 2.8k | `simBlockG` 16.7k |
| **total** | **~42k** | **~145k** |

The original measurement plan:
- Record, with `#count_heartbeats` and `stack.sh` wall times: ac-otp `Lang.lean` per theorem (today:
  components ~70k, coupling 30.3k, bookkeeping 27.3k, blocking 16.7k), the hand proof
  (`Secure.lean`, `Compose.lean`), and ac-lang's test suite time.
- Targets: **pad proof from generated systems ≤ the hand proof (~30k)**; pad file elaboration and
  ac-lang test time not worse than today.

## Phase 1 — resources without a relay (§3) [x] (this commit)

*Landed:* `CIface.unsum`/`QIface.unsum` (a resource on the classical sum, read port by port on the
core's sum); `N := (CIface.unsum N.res).toConv`. Pad: KEY 9.5k → 6.6k, AUT and SEC 18.0k → 12.7k,
total 145k → 133.5k. ac-classical needed no new lemma: `res_step` applies through `unsum`, which
reduces port by port.
- `ACLang/Target/Eff/Defs.lean`: `CIface.Handler.sys init h : Converter ∅ (H.iface ⊕ᵢ E.iface)`, a
  resource on the core's sum directly, its step defined by cases on the port
  (`.inl i => (h.answer (.inl i)).close`, `.inr j => …`): the faces agree per constructor by `rfl`,
  so no relay and no `eqToHom`.
- `ACLang/Elab/Decl.lean` (`emitSystem`): `N := CIface.Handler.sys N.init N.handler`. `N.res` stays
  (Simulate, Takeover use it). Quantum resources (`QIface`) likewise if the same trick types; else
  left as they are, recorded.
- ac-classical `Run.lean`: `sys_step` (the step as the handler's kernel), the reading lemma users
  rewrite with.
- Update `ACLangTest/Lang/Meaning.lean` (pins `N`'s shape), the pad (`Lang.lean`), the manual.
- *Done when:* stack green; pad components (KEY, AUT, SEC) measured again.

## Phase 2 — state as one register holding a named structure (§2) — measured, dropped

*Measured 2026-10-23:* `SEC` written by hand with its state as one register of a structure
(`{ s with msg := … }`) against the generated field-per-register `SEC`: the same equivalence proof
costs 12.2k against 12.7k (4%). Not measurably faster, so dropped (user: "whatever is faster"); no
`canEquiv` requirement on models. Readable states come from Phase 3 instead, where the user states a
coupling on the fused worlds' states. The original idea:
- Elaborator (`Elab/Decl.lean` `cState`, `Elab/Resource.lean`, `Elab/Converter.lean`, `Elab/Stmt.lean`):
  generate `structure N.State where msg : Option M; released : Bool` (fields as declared); the
  state is **one register** of `N.State` (`Ts = [RegTy.of N.State]`); handlers read `s.msg`, write
  `{ s with msg := … }`. One `case` per question instead of one per field: smaller compiled code,
  cheaper reading lemmas, readable goals.
- `ACLang/Target/Classical.lean`: `Classical` gains `canEquiv : Can X → (X ≃ Y) → Can Y`, so a model
  holds a generated structure because it holds its fields. ac-classical's instance: trivial.
  Requirement recorded for ac-quantum. *User: "whatever is faster"* — so this is measured against
  field-per-register with named accessors on the pad and the ac-lang tests, and the faster one is
  kept (the numbers recorded either way).
- Parties' and simulators' states likewise; `Unit`-state converters keep `Ts = []`.
- *Done when:* ac-lang tests green (panels/`#generated` outputs updated), stack green, pad updated and
  measured.

## Phase 3 — fusion and couplings (§4), the main payoff [x] (2026-10-24), target missed by 1.5×

*Landed:* the pad's claim from the generated systems in one tactic, `by_coupling κG up to νG [SEC,
otp_secure, KEY, AUT, otp, deliverA, deliverS] with c s r`, then the pad's three equations:
**45.4k heartbeats** (hand proof ~42k, before 133.5k; target ≤ ~30k missed), standard axioms, no
unsealing. Where it differs from the plan:
- *Fusion is in ac-helpers* (`ACHelpers/Fuse/`: `Rename`, `Basic`, `Tactic`), not ac-lang's
  `Target`: the elaborator does not need it. It is a tactic, `fuse_q [N, …]`, not a generated
  `fuse c` command; still on demand, and still no search: it reads the world's line off the core's
  structural lemmas. Pairs needed no lemma of their own (`pair` unfolds to `par`, then whiskers).
- *The coupling is in ac-classical* (`ACClassical/Coupling.lean`), for `KlPMF`, not ac-helpers over a
  `ClassicalKernels` class: the obligations are `toPMF` equations, and no second model exists to
  test the class against. **For ac-quantum:** abstract `res_equiv_of_coupling` over such a class
  when its classical registers need it; `fuse_q` is model-generic already.
- *Tactics, not a command*: `couple κ up to ν [N, …]` (two worlds), `couple_map f [N, …]` (two
  converters, `conv_equiv_of_map`, for availability), `by_coupling` (both, for `c.statement`). The
  user's theorem states `c.statement`, which `checkSecurity` already guards, so no new declaration
  form was needed.
- Where the cost is (`#count_heartbeats`, pad): fusion ~12k (real world 9.6k, was 28.5k before the
  relay-as-it-stands lemmas and aimed rewrites), the normaliser's equations ~9k, the coupling's ~18k,
  availability ~4k. What is left is in defeq checks on the fused handler's types and ports
  (`diagnostics`: `Sum.casesOn` ~10k unfoldings, `List.rec` ~5k from `Vals (T₂ ++ T₁)`, `Relabel.f`
  ~5k). Next: normalise each relabelling's `f` to a flat function when fusing, and compute each
  world's ports once for both equation sets.
Model-generic fusion lemmas, proved once in `ACLang/Target/Simulate/` on top of the existing
`Simulation.equiv` / `SimulationBeside.equiv` (register β-law only, so quantum-safe):
1. **stack**: a classical converter on a classical resource `≈` one classical resource whose
   handler is the converter's code with the resource's handler substituted (`Eff.interp`), state
   the pair of states;
2. **beside**: the same when the converter passes some ports on (`parL`/`parR`);
3. **pair**: two classical resources side by side `≈` one, on the `Relabel.mid`-regrouped ports;
4. **relay**: a classical resource behind a relay `≈` the resource with its handler's ports renamed.
- **Generated, on demand**: a new command `fuse c` (or used by `proof … by coupling`, below) emits
  `c.real_fused : realWorld ≈ (sys i h).toConv` and `c.ideal_fused`, the proof a chain of 1–4 the
  elaborator reads off the claim's own structure (it built the worlds): no search, no `simp` on
  worlds. On demand, so claims nobody proves cost nothing.
- **Couplings, for classical code in any model** (ac-helpers, `ACHelpers/Classical/Coupling.lean`;
  user: ac-quantum will run classical post-processing too, so the classical subset of every model
  should benefit). A class `ClassicalKernels C` says how a model reads its classical part: a morphism
  between register objects is a Markov kernel (`PMF`), faithfully, and classical code is the `PMF`
  computation `toPMF` describes. Over it: two classical resources are `≈` when a kernel
  `κ : S → PMF S'` commutes with init and every step, stated on the handlers' code (Lean
  functions); an *up to invariant* form (normaliser, as `HomOn`); deterministic `f` as the special
  case. ac-classical gives the `KlPMF` instance (from `Eff.lean`/`Run.lean`); ac-quantum will give
  one for its classical registers.
- **The proof command** (ac-helpers, with the coupling theorem): `proof otp_secure by coupling κ
  [up to I]` fuses both worlds, applies the
  coupling theorem, and leaves the user only Lean-level obligations, one per port (`cases j`),
  plus availability from security (`Secure.available_of_equiv`, with the blocker stack fused the
  same way). It declares `c.holds : c.statement` through `checkSecurity`.
- Reprove the pad with it; `Lang.lean` shrinks to spec + coupling + obligations.
- *Done when:* `otp_secure` proved by `coupling`, standard axioms, **≤ ~30k heartbeats**; the manual
  §9 rewritten around it.

## Phase 4 — the rest (§5, §6, §7) [x] (2026-10-24), lazy editor work deferred

*Landed:* no unsealing (the tactics unfold generated definitions by `N.eq_def`); `split_port j`
(ac-helpers, on ac-lang's `splitPort`); the `for` trap fixed — it was membership, `k in m`, a bare
term parser that read Lean's `for x in xs`; it is now read only as a condition (`when`, `and`, `or`)
or parenthesised, and specifications are unchanged. *Deferred:* lazy certificates and folds: compile
time, not proof time (the priority), and ac-classical uses `N.askCode`; measure before changing.
- **No unsealing needed** (§5): reading/fusion lemmas are the interface; generated definitions stay
  sealed; `unseal_spec` kept for power users, documented as such.
- **Tooling traps** (§6): `runE_ask`-style lemmas (result type free) for every `Eff` reading; a
  generated port-splitting tactic per face (or `@[cases_eliminator]`); scope the language's `for`
  statement so it cannot capture Lean's `for` in meta code under `open AcSpec` (`Syntax.lean`
  `sFor`).
- **Lazy editor work** (§7): `N.asks` certificates generated when `#strength`/`strength` first
  needs them, not at declaration; budget/strength folds computed only when a model or discharge
  exists (measure; keep eager if lazy is not measurably faster).

## Phase 5 — composability, docs, records [x] (2026-10-24)

*Landed:* ac-otp `Lang.lean`: key truncation (`trunc_holds`, `by_coupling` and one `simp`, 11.7k)
then the pad; `pipe_secure_holds := pipe_secure.proof G (trunc_holds G) (otp_secure_holds G)`, the
pad's proof verbatim, standard axioms. Manual §9 rewritten (fusion, couplings, the tactics);
`AGENTS.md` records in ac-lang, ac-helpers, ac-classical, ac-otp.
- ac-otp: a pipeline claim with the pad as a step (key truncation `;` pad, as `Compose.lean` does by
  hand), whose `c.proof` takes `otp_secure_holds` verbatim — the test that reuse is verbatim.
- Manual: §4 (resources), §9 (proving: fusion, coupling), §11 untouched; module map; `AGENTS.md`
  (ac-lang, ac-classical, ac-otp) with before/after numbers; this plan copied to
  `ac-lang/plans/fast-proofs.md` (rule 5: plans for agents live in the repo).

## Risks
- Phase 1 for quantum faces, Phase 2's single register, Phase 3's lemma 3 (pair) are the least
  certain; each is gated, and the fallback is to keep today's shape for that case and record it.
- Elaboration time: structures and on-demand fusion add declarations; measured per phase.
- ac-classical must then require ac-helpers (the stack's documented layout, not yet its lakefile)
  to give the `ClassicalKernels KlPMF` instance; its lakefile is the ac-classical session's
  current work, so this is agreed with it first.
- Other sessions are active (ac-classical-0a in ac-classical/ac-lang `Strength.lean`): announce each
  phase's files first, commit by explicit path.

## Verification
- Per phase: `./build.sh test` in ac-lang (tests + manual check), then `ac-core/scripts/stack.sh`.
- `#print axioms` on `otp_secure_holds` and every fusion/coupling theorem: the standard three.
- `#count_heartbeats` before/after, recorded in `AGENTS.md`; the Phase 5 pipeline test builds.
