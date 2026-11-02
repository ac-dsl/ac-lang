# Plan: cheap proofs on generated terms (technique first, DSL shape second)

**Status:** experiments E1–E5 designed 2026-10-31; the proposal is drafted after them. Supersedes
`worlds-as-data.md` (its P0 table stays valid; its P1 prototype is shelved, see below).

> **Scaffolding note (v0.1).** The files named `Bench/...` below were benchmark scaffolding in
> `ac-classical/ACClassicalTest/Bench/`. They were never committed, so they are not part of the release.
> What each did is described where it is cited: generated claims of the shapes `Wide{n}` (n resources side
> by side under one converter), `Fields{n}` (one resource with n state fields), `Toy{n}` (the
> `authenticate` world with n wires), profiled with `set_option diagnostics true`, `trace.profiler`, and
> `IO.getNumHeartbeats` around the phases of `couple_inv`. The permanent guards are
> `ACClassicalTest/Coupling.lean` and `ACLangTest/Lang/Pipeline.lean`.

## Goal

Prove claims in the cheapest way, in two parts: (1) the DSL emits terms in the shape the cheapest
technique consumes; (2) an agent guide of techniques and pitfalls (`ac-helpers/doc/proving.md`).
No optimisation without a technique in mind (user, 2026-10-30).

## What the studies established (`ac-classical/ACClassicalTest/Bench/{Study123,Study456}/STUDY.md`, `Bench/*.lean`)

Heartbeats, deterministic (reruns match exactly).
- **Composition is free**: `c.proof` applies in ~20; core `par`/`seq`/`mono` ~0.35k per tree level.
  The cost is always a base step.
- **Cost is unfolding a composite world, not the mathematics** (hand n=2 sum: 89% unfolding).
- **Monolithic wide steps are superlinear**: sum of n keys, `by_coupling`: fusion 11k/29k/112k and
  whole 22k/63k/258k at n=2/4/8. Toy of the `authenticate` shape (n parallel wires, math open):
  fusion 22.6k/44.8k/80.7k/212.6k and `couple_inv` setup 72.9k/184k/413k/**1.65M** at n=1/2/3/5, i.e.
  setup ~ n^1.9.
- **Composed**: the binary sum proved once then `par`/`seq`/`mono`: 12.5k/13.2k/14.0k at n=2/4/8
  (hand statements, balanced tree; not yet bridged to a generated statement).
- **Pad / truncation are near the floor**: generated 45.5k vs hand 41.8k vs tuned hand 32.3k;
  truncation 12.1k vs generic `mapConv` lemma 6.2k once + 0.1k per instance.
- **`couple_inv` waste** on the real F14 world (193k): `init_inv` `try simp` ~50k; step code computed
  twice (~26k + ~27k); fusion 24k; the author's math ~64k.
- **Game hops** (`sig_scheme_holds` 105k): ~70% setup, ~20% math; the VCVio reduction hops
  (`forger_keys` 132k, …) are mathematics, outside this plan.
- **Defects**: F3 (pipeline claim's blocker spelled as an expansion, not `c.zeta`); `ac_norm` fails
  silently on a `pair` inside a `pair`; fused state is in reverse declaration order; no
  `Converter.HomOn`.

Worlds-as-data (one fusion theorem over a `World` inductive) is **shelved**: nothing in the studies
needs it, and it would not give compositionality. Revisit only if E3 shows the superlinearity is term
size rather than the number of equations.

## Open questions → experiments

Rules: no agents; run in the background with output to a file, one measurement at a time; no library
edits (local copies in `Bench/`); `#count_heartbeats in`, standard axioms; record in the table below.

**E1 — withdrawn (2026-10-31).** It assumed the toy's n wires are n independent copies, so that the
world is `c || c || …`. They are not: the n wires share one `TSIG` and one `CHANNEL`, read by one
converter. `||` over the n=1 claim would be a different statement (n signing services). The toy's
n measures width with shared state, the same axis as Wide. `||` applies only to genuinely independent
parts; whether `authenticate`-like protocols have any is E5.

**E2 — compose a generated wide claim.** The 8-key sum as a pipeline of generated binary claims,
`(sum2 || sum2) ; sum2` (n=4), then n=8, each binary step proved by `by_coupling` at n=2 (~22k).
Closes the "not bridged to the generated statement" gap. *Decides:* whether the DSL as it is already
gives linear cost for associative wide steps; what the user writes; whether blockers line up.

**E3 — where does n² come from?** On the toy at n = 1, 2, 3 (5 if time), with Auth2's masked tactic:
count the equation goals (ports × state cases) and split the cost into fusion / `init_inv` /
`step_inv` / step equation. *Decides:* inherent (goal count ∝ n², only decomposition helps) or
fixable (term size; then tactic work or the shelved `World` idea).

**E4 — tactic fixes, prototyped locally.** In a local copy of `couple_inv`: (a) share the step
computation between the invariant and the equation; (b) replace `init_inv`'s `try simp` by a targeted
`rfl`/`decide`. Measure on the toy n = 1, 2, 3 and the real `authenticate`. *Decides:* the bar for
monolithic proofs (up to ~75k of 193k expected, unverified) and the size of the change to ac-classical.

**E5 — is `authenticate` decomposable? (paper, no Lean, ~30 min).** List its components (SIG, WIRE,
alice, bob, relay, zeta, CHANNEL, quiet) and say which parts are independent `par` or sequential `seq`
steps and which share state. *Decides:* whether E1/E2's gains reach the motivating case or only
toys. Also answers the user's point that real protocols reduce through hybrids, i.e. more claims.

## Decision rules (before drafting the proposal)

- E1 and E2 near-linear, and E5 says `authenticate`-like worlds split → the proposal centres on
  **decomposition**: DSL support for it (F3 fix, tree-shaped protocols, helpers `vac`/`vacS`/`cons_any`),
  the guide saying "split first".
- E3 inherent and E5 says no split → monolithic proofs stay quadratic; the proposal adds the E4
  tactic fixes and says so plainly.
- E3 fixable → reopen flat/worlds-as-data with E3's cause as its spec.

## Already worth doing, whatever the experiments say (small, measured)

- Port the pad tricks to `by_coupling` where they apply (flatten the ideal first; cheap unit `init`:
  `det_norm; ofKernel_ext; cases u; simp`, 5.1k → 1.4k).
- Make `ac_norm` fail loudly on nested `pair`; fix the reversed state order or document it.
- F3 fix in the elaborator (`c.zeta` as an atom in the statement's blocker).
- Write `ac-helpers/doc/proving.md` from the two `STUDY.md` files.

## Results

| E | status | numbers |
|---|---|---|
| E1 | withdrawn (wrong premise) | see above |
| E2 | **blocked in the DSL today** (`Bench/E/E2.lean`) | `protocol sumpar := sum_secure \|\| sum_secure` 16, its claim 3.35k, `protocol sum4 := sumpar_secure ; sum_secure` 16, but `claim sum4_secure` fails: unsolved blocker goals (the statement spells `sumpar`'s blocker as an expansion, `sumpar_secure.zeta` is an atom: F3's mechanism, here for `(a \|\| b) ; c`, not only `\|\|` over a pipeline). The `^` variant fails the S10 grouping check (`[o : KEY G] ^ n` vs `[k1, k2]`). Parentheses are not allowed in a pipeline. Re-run after the F3 fix. By hand on the core the tree costs 12.5k/13.2k/14.0k (Study123 (iv)). |
| E3 | not started | |
| E4 | not started | |
| E5 | not started | |

## Diagnostic round (2026-10-31): where the DSL falls short

Tests are A/B on the DSL's own output, one factor changed (user, 2026-10-31: the job is to diagnose
the DSL, not to change it to make tests pass). Files: `ac-classical/ACClassicalTest/Bench/D/`.

**D1 — fusion profile, Wide2/4/8** (`set_option diagnostics true`; counts per doubling of n):

| counter | n=2 | n=4 | n=8 | growth |
|---|---|---|---|---|
| `Sum.rec` unfolds | 574 | 2,246 | 11,478 | x3.9, x5.1 |
| `AC.Interface.sum` | 4,825 | 12,845 | 44,001 | x2.7, x3.4 |
| `Sum.casesOn` | 2,764 | 7,806 | 29,250 | x2.8, x3.7 |
| `AC.Relabel.f` / `.comp` / `.sum` | 592 / 996 / 660 | 1,964 / 2,928 / 1,840 | 9,236 / 10,760 / 6,680 | x3.3-4.7 |
| `Interface.Port` | 2,451 | 5,832 | 19,520 | x2.4, x3.3 |
| kernel `Sum.casesOn` | 324 | 970 | 3,910 | x3.0, x4.0 |
| roughly linear: `Converter.relay`, `CIface.iface`, `KEY.A/B/E/H`, `CIface.Handler.conv` | | | | x1.7-2.4 |

Reading: the superlinear counters are all the **port-sum machinery** (`Interface.sum`, `Sum.casesOn`,
`Sum.rec`, relabellings); resources, handlers and relays are about linear. A world of n assumed
resources has a port type nested n deep; each port is a chain of `Sum.casesOn` as long as the nest,
and there are ~n ports: ~n². Inferred from counters; D2 tests it directly.

**D2 — same sum, one flat resource** (`D2F{2,4,8}.lean`: `KEYS` holds the n keys, 2n ports; math open):

| | n=2 | n=4 | n=8 |
|---|---|---|---|
| fusion alone, n resources (Wide) | 11.4k | 28.6k | 112.3k |
| fusion alone, one resource | 6.3k | 6.6k | 7.1k |
| whole `by_coupling`, n resources (Wide) | 21.8k | 62.6k | 257.7k |
| whole `by_coupling`, one resource | 12.9k | 14.9k | 21.6k |

Confirmed: **the cost is the routing of an `assumes` list as nested binary `Interface.sum`, not the
amount of state or the number of ports.** The statements differ (assumption `KEYS` vs a pair of n
`KEY`s): the bridge is a `pair ≈ flat` lemma, proved once for n-ary pairs (noted missing in Study123).

**D3 — depth or count? (attempted)** Wide8 with the assumptions grouped as a balanced bundle
(`D3B8.lean`): not expressible. A protocol's `assumes` list is flat and has no bundle syntax, so the
claim's grouping does not match (type mismatch at the claim). The nesting shape of `assumes` is fixed
by the DSL. Not pursued.

**Diagnosis so far (DSL shortfall #1):** a protocol over k assumed resources is a k-deep nest of
binary `Interface.sum`, whose cost on every port is its depth; a proof that touches the ports pays
~k² (Wide: 22k → 63k → 258k; flat: 13k → 15k → 22k). Candidate fixes, to be measured: (a) emit the
`assumes` list as one n-ary interface (a flat indexed port type) with a generic `pair ≈ flat`; (b) a
fusion that flattens `pair` nests once, by a lemma proved by induction on the nest.

Still open: D4 (equation-goal count vs per-goal cost, Toy1/2/3) and the same A/B on the shared-state
toy; E5 (does `authenticate` have this shape? its world is 9 components, 1 wire).

**D4 — goals or per-goal cost?** (`D4Tac.lean`: `couple_inv` logging heartbeats per phase; Toy1/2/3)

| | n=1 | n=2 | n=3 |
|---|---|---|---|
| equation goals | 3 | 3 | 3 |
| `step_inv` total / per goal | 18.5k / 6.2k | 56.2k / 18.7k | 140.8k / 46.9k |
| `step_equiv` total (the same code again) | 19.6k | 57.4k | 142.0k |
| fusion | 21.2k | 42.3k | 76.5k |
| both inits | 3.8k | 5.5k | 7.4k |

The goal count is constant, so the quadratic growth is **per-goal term cost** (x3.0 then x2.5 per
step): not inherent. The step code is computed twice, ~equal both times. `init_inv` is small in the
toy (2-5k), against ~50k on the real `authenticate` world: that cost comes from something the toy
lacks (the signing table, VCVio's `Map`) and is unexplained.

**E5 — is `authenticate` wide?** No: it assumes two resources (`sig : SIG`, `wire : WIRE`) and builds
`CHANNEL`; its "nine components" are those two, alice and bob, three blockers (`idle_sig`, `relay`,
`zeta`), `CHANNEL` and `quiet`. So D2's nested-`assumes` defect is not what costs F14; the toy at
n=1 has the same shape (fusion 22.6k, setup 73k). **D1 on Toy1** shows the same counters on top
(`Interface.sum` 9.0k, `Interface.q` 8.1k, `CIface.iface` 6.1k, `Sum.casesOn` 5.1k, `Sum.rec` 1.7k):
the port-sum machinery dominates here too, from the depth of the blocker/relay stack rather than the
width of `assumes`. Not yet shown: that the cost grows with that depth (no depth knob in the toy;
its n adds width and depth together).

## Proposal (draft, 2026-10-31)

DSL shortfalls found, ranked by evidence and size. Each fix is gated by the measurement named.

1. **The world's ports are nested binary sums, and every port pays the nest's depth** (assumes-list
   width: D1, D2; stack depth: D1 on Toy1, D4). Wide: 22k -> 63k -> 258k against 13k -> 15k -> 22k
   flat. Direction: fusion flattens a nest once, by a lemma proved once by induction on the nest
   (`pair ≈ flat`, n-ary); or the DSL emits n-ary indexed interfaces. *Gate:* a prototype in
   `Bench/` brings Wide8 fusion from 112k to under 15k with the statement unchanged. This is the
   "one general theorem" the user asked for, and it does not need a per-claim proof.
2. **`couple_inv` computes the step twice** (D4: ~equal `step_inv` and `step_equiv`). Share the
   computed step. *Gate:* toy n=3 setup 413k -> about 270k; real `authenticate` availability -26k.
3. **`init_inv` costs ~50k on the real world, ~3k on the toy** (unexplained). *First:* profile it on
   the real world (D1-style) before proposing anything.
4. **Composition is blocked in the DSL** (F3, here also `(a || b) ; c`, E2): `claim` fails on the
   blocker's spelling. Core-level composition is cheap (0.35k per level), so this is a pure DSL
   defect. Fix: `c.zeta` as an atom in the statement. Worth it for protocols that split by `par`; E5
   says `authenticate` does not, its split is hybrids by `seq`.
5. **Small ones**: `ac_norm` fails silently on a `pair` in a `pair` (error only at the final `rfl`);
   the fused state is in reverse declaration order; `assumes` has no bundle syntax; no
   `Converter.HomOn`.
6. **The guide** `ac-helpers/doc/proving.md`: the two studies' techniques table, the pad tricks (flatten
   the ideal first; cheap unit `init`: 41.8k -> 32.3k by hand), the pitfalls.

Order: 2 (small, local, ac-classical), then 1's prototype (the biggest lever), then 3 (profile) and
4; 6 alongside.

## Refinement of shortfall 1 (2026-10-31, after reading the fused goal)

`fuse_only` on Wide4 (`Bench/D/P4.lean`) shows the fused resource as `(h.mapPorts r).res i` where
`r.f` is a **composition of ~n² small relabellings**: `sumRelabel`, `braid`, `assocInv`, `id.sum`,
`comp`, each a term of nest depth n (`((KEY.E G).sum ((KEY.E G).sum …))`). Every use of a port
evaluates the whole composite, in every equation goal. D4 on the step phase (Toy3, threshold 3000):
`Sum.casesOn` 92k, `Interface.Port` 78k, `Interface.sum` 68k, `Relabel.f` 38k, `Sum.map`/`Sum.elim`
24k each, `List.rec` 17k and `Vals` 14k (the state tuple appends). So the cost sits in (i) composite
port relabellings, and (ii) the `Vals (T₂ ++ T₁)` state recursion.

So the cure is **not first a `pair ≈ flat` lemma** (that was my first guess, and understated the
work). It is a **relabelling normal form in the fusion tactic**, already on ac-helpers' pending list:
when fusing, replace each composite `r.f` by one flat `match` on the ports (computed once at the meta
level by evaluating the composite on each port constructor, with `funext; cases; rfl` as the proof),
and state `Vals` as a nested product instead of `Vals (T₂ ++ T₁)`. Local to ac-helpers; no change
to statements, the elaborator or ac-core. Risk: the leaf port types need case-splitting (`splitPort`
exists); the equality proof itself does one evaluation per port, so the gain depends on the
composite being re-evaluated many times afterwards (3 goals x 2 phases x every port reference).
Estimated half a day to a day; payoff is bounded by the D2 flat figures (Wide8 fusion 7k vs 112k).

## Loop log (hypothesis -> test -> implement -> re-test)

**H2 (2026-10-31): `split_state`'s `stuckOn` re-walks a heavily shared term.** Profiler by category
(Toy2 setup): tactic execution 9.9 s, `simp` 5.4 s, kernel 1.0 s, instances 0.1 s; `split_state`
alone ~6.8 s (four runs of 1-2.5 s), more than any `simp`. `stuckOn` recursed over the whole goal
(types and implicit arguments, i.e. the nested sum types) with no memo. *Test* (`Bench/D/D5Tac.lean`,
a memoised copy): `step_inv + step_equiv` at n=1/2/3 went 38.1k/113.6k/282.8k -> 23.4k/45.8k/72.9k;
growth per added wire x3.0, x2.5 -> x2.0, x1.6. *Implemented*: `stuckOn` in `ac-classical/ACClassical/
Coupling.lean` searches each subterm once (5 lines, same result: a pure function of the term).
*Re-test* (same benches, library rebuilt): pad `by_coupling` 45.5k -> 43.9k; toy setup n=1/2/3/5
72.9k/184.2k/413.2k/1651.6k -> 58.1k/116.4k/203.2k/549.5k (growth n^1.9 -> n^1.4); real `authenticate`
availability 192.9k -> 173.5k, `real_mid` 65.2k -> 60.6k, `ideal_mid` 54.4k -> 53.7k; Wide4/8 unchanged
(62.6k/257.6k: they split no state, so their cost is not here).

Stack check after H2: `scripts/stack.sh ac-classical ac-otp ac-schnorr` green (the real proofs,
`authenticate_holds` included, still check). Edit uncommitted.

**H3 (fusion has an unmemoised traversal): partly refuted.** Profiler on `fuse_only` (Wide8): `simp`
3.3 s of 4.1 s tactic time, kernel 0.6 s, instances 0.1 s; trace: the ideal world fuses in 0.22 s,
the real one in 8.3 s (traced): the opening `simp only` 1.7 s, then ~16 fold steps of 0.13-0.37 s,
each growing with the line (`rw [fuse_beside_q_assoc]`, `q_whiskerRight_conj`, `tidyRest`,
`by ports_rfl` side goals). No single bottleneck: a per-step cost growing with the line's size, i.e.
the composite relabellings it carries. Fixing it is the relabelling normal form (bigger job), not a
five-line change.

**H5 (the real `init_inv`, 50k, is tactic overhead): refuted** (`Bench/D/D6Tac.lean`, the obligation
under four tactics from one saved state): the setup is 0.4-0.9k (`fused_simp`, `simp only`); the 50k
is the default `simp` working on the mathematics of the initial state (key generation, the empty
`Map`), wherever it runs (V0 50.0k + 2.8k; V1 0.86k + 49.2k). A targeted-lemma proof of that bullet
is the lever, and it is the proof author's, not the DSL's.

**Real `authenticate` availability after H2 (173.5k), by phase** (`D4Tac.lean` on the real world):
fusion 22.6k; `init_inv` 50.0k (math); `step_inv` 11.7k + 1.6k split; `step_equiv` 12.4k + 1.6k split;
`init_equiv` 1.6k; the author's bullets ~72k. So about 40k of 174k is machinery the DSL's shape
controls (fusion, steps); ~120k is the proof's own mathematics.

**H6 (share the step computation between `step_inv` and `step_equiv`)**: ~12k of 174k (7%) on the
real world, about half of the step phase on the toy. Needs the two obligations to share a computed
`toPMF (h j q v)` (a change of `res_equiv_of_inv`'s statement shape, in ac-classical). Open; modest.

## Implementation round (2026-10-31, plan `apply the measured findings`)

Baseline harness (script in the scratchpad; figures are `#count_heartbeats`, deterministic). "H2" is
the `stuckOn` memo; each later column is cumulative.

| theorem / bench | before H2 | H2 | + I1 shared step | + I2 proof abstraction |
|---|---|---|---|---|
| pad `otp_secure_holds` | 45.5k | 43.9k | 43.9k | **42.0k** |
| `trunc_holds` | 11.7k | 11.7k | 11.7k | 11.5k |
| `sig_scheme_holds` | 105.4k | 92.4k | 92.4k | **85.6k** |
| `auth_avail_world` | 192.9k | 173.5k | 160.3k | **135.0k** |
| `real_mid` | 65.2k | 60.6k | 60.6k | **45.7k** |
| `ideal_mid` | 54.4k | 53.7k | 48.8k | 47.3k |
| Toy3 fusion / setup | 80.7k / 413.2k | 80.7k / 203.2k | 80.7k / 157.3k | **48.8k / 100.6k** |
| Toy5 fusion / setup | 212.6k / 1651.6k | 212.6k / 549.5k | 212.6k / 444.6k | **102.8k / 254.1k** |
| Wide4 fusion / whole | 28.6k / 62.6k | same | same | 25.8k / 54.3k |
| Wide8 fusion / whole | 112.3k / 257.7k | same | same | **86.7k / 183.5k** |

**I1 (done, `ACClassical/Coupling.lean`)**: `couple_inv`'s two step obligations are stated as one
conjunction (`res_equiv_of_inv_both`), so `simp` computes the shared `toPMF (h j q w)` once, then
`coupleStepsBoth` splits each port's goal back into the invariant half and the equation half, in the
original goal order (the users' bullets are unchanged). Step phase -45%; real availability -7.6%.

**I2 (done in part, `ACHelpers/Fuse/Tactic.lean`)**: the real-world line of `fuse_q` is a DAG of ~2k
nodes but a TREE of 24M at Wide8 (n^3; `Bench/D/D8Tac.lean`), because the `by ports_rfl` proofs of every
absorbed relay repeat the composite relabelling and the next handler contains them; every traversal
that is not sharing-aware pays the tree. `abstractLine` (Lean's `abstractNestedProofs` on the line,
defeq by proof irrelevance) after each fold step: tree 23.8M -> 270k at Wide8. Gate (Wide8 fusion
< 60k) **not met**: 86.7k, because the type-level reduction through the nested port sums is untouched
(D1 counters unchanged, e.g. `Interface.sum` 44.0k). Tried and dropped (no gain, +LOC): abstracting
after the opening `simp`; abstracting after each `rw` before `tidyRest` (-1%).

**I4 (not pursued)**: the remaining Wide cost is the nest depth of `pair` for a flat `assumes` list
(right-nested by `nestR`, `Elab/Claim.lean`). A balanced nest is an invasive change of statements and
faces with an unproven gain (D3 inexpressible), and no example needs it (pad, `sig_scheme`,
`authenticate` assume two resources). Wide worlds: write the resources as one (D2: 7k fusion at n=8),
recorded in the guide.

**I3 (done, `ACLang/Elab/Pipeline.lean` `elabClaimPipe`)**: `c.zeta` is defined before the statement and a
plain pipeline's proof is restated with it in the assumed-side blocker (`congr_block`, `Equiv.refl`: `c.zeta`
is still reducible inside its own command). `(a || b) ; c`, `||` over a pipeline claim, and `^` over one now
declare. Test: `ACLangTest/Lang/Pipeline.lean` (three new shapes). Decomposition test of the first
question: the 8-key sum as a tree of generated binary claims (`Bench/E/E2b.lean`, `sum8_holds`): the
composition costs ~16k heartbeats (declarations 3.6k + 3.0k + 5.2k + 4.4k, applying the proofs 23 + 30), plus
the binary step's proof once (~22k): ~38k, against 183.5k for the monolithic claim with its mathematics
left open. Standard axioms.

## State at the end of the round

Full stack (`ac-core/scripts/stack.sh`: ac-core, ac-lang, ac-helpers, ac-classical, ac-otp, ac-schnorr)
green. Headline proofs, heartbeats, before the round -> now: pad 45.5k -> 42.0k; `trunc_holds` 11.7k -> 11.5k;
`sig_scheme_holds` 105.4k -> 85.6k; `auth_avail_world` 192.9k -> 135.0k; `real_mid` 65.2k -> 45.7k;
`ideal_mid` 54.4k -> 47.3k; toy (`authenticate` shape) n=5 setup 1651.6k -> 254.1k. The standard axioms
are unchanged (`otp_secure_holds`, `pipe_secure_holds` checked; the ac-schnorr `#print axioms` are frozen
by `#guard_msgs` and still match).

Edits (all **uncommitted**): `ac-classical/ACClassical/Coupling.lean` (stuckOn memo, shared step),
`ac-helpers/ACHelpers/Fuse/Tactic.lean` (`abstractLine`), `ac-lang/ACLang/Elab/Pipeline.lean` (F3),
`ac-lang/ACLangTest/Lang/Pipeline.lean` (test), the five `AGENTS.md`, `ac-helpers/doc/proving.md`,
`plans/{cheap-proofs,study-shapes-1-3,study-shapes-4-6,worlds-as-data}.md`.

Left in place for the user to delete: `ac-classical/ACClassicalTest/Bench/` (all scaffolding: benches,
the agents' study files, the profiling tactics; not imported by `ACClassicalTest.lean`; the two studies'
reports are copied to `plans/`).

Open: the type-level cost of a flat `assumes` list (I4, not pursued); fusion's remaining per-step growth;
`init_inv`'s default `simp` in ac-schnorr (mathematics); the unexplained gap between the toy and the real
world's `init_inv`.

## Round 2 (2026-11-02): `init_inv` was the tactic's `simp`

Sorrying each author bullet of `auth_avail_world` (135k) showed the bullets cost ~40k and the setup ~87k; with
`all_goals sorry` and `couple_inv`'s `init` as `simp only` the setup fell to 35k. The preparation goals are
now computed by `fused_simp` with `PMF.mem_support_{bind_iff,pure_iff,uniformOfFintype}` and the binder
lemmas: **135k -> 85k**, the author's preparation bullet becoming `rintro _ x hx rfl; simp [keygen] at hx; ...`
(ac-classical `couple_inv`, ac-schnorr `Authenticate.lean`). H5 above was right that the cost is not
mathematics; the 50k was default `simp` on the nest of fused code. Gate (<= 110k) met.

## C0 (2026-11-02): balanced `assumes` nest, measured by hand: gate not met

Before touching the elaborator (`injTerm`, layouts and `Lay.relabel` all assume the right nest), the
hypothesis was priced on the resources alone, no protocol: `n` copies of a one-field resource paired
right-nested versus balanced, `fuse_q` on the pair (ac-helpers, heartbeats):

| n | 2 | 4 | 8 | 16 | 32 | 64 |
|---|---|---|---|---|---|---|
| right-nested | 3.0k | 9.9k | 34.9k | 143.7k | 689.2k | `simp` fails |
| balanced | 2.8k | 9.1k | 26.5k | 82.5k | 284.8k | 1077.6k |
| saving | 7% | 8% | 24% | 43% | 59% | right-nested does not finish |

(32 and 64 measured with `-DmaxHeartbeats=20000000` on the command line, scratch only; the right-nested 64
fails with a `simp` error, cause not examined.) The saving compounds with width, as suspected, but both
shapes stay superlinear (balanced ~n^1.8), and at the sizes that occur (2 to 8) it is 7 to 24%, not the 65%
(87k -> 30k) the gate asked for. Depth is a second-order cost; the first is the count of pieces the fold
absorbs. Balancing would only matter for worlds of 32+ resources, which no example approaches. Dropped
(branch deleted, nothing changed). A wide step stays cheapest as binary claims composed by `‖`/`;`, or as one resource.
 (P0, 2026-10-30, before any change)

Heartbeats, default limit 200000. Suite: scaffolding in ac-classical (`by_coupling` lives there).

there and ac-classical requires ac-helpers). Scaffolding, not imported by `ACClassicalTest.lean`;
delete when the work lands. Equations' mathematics left as `sorry` (`all_goals sorry`) except the
pad: the benches price the machinery, not the cryptography. Generated by a script from one template.

| bench | what scales | fusion alone | whole `by_coupling` |
|---|---|---|---|
| `Pad` | the pad (3 equations, real proof) | 12.7k | 45.5k |
| `Wide2` | 2 resources side by side under one protocol | 11.4k | 21.8k |
| `Wide4` | 4 | 28.6k | 62.6k |
| `Wide8` | 8 | **112k** | **257.7k** (over the limit) |
| `Fields2` | one resource with 2 state fields, forwarder | 3.1k | 8.0k |
| `Fields4` | 4 fields | 3.6k | 12.4k |
| `Fields8` | 8 fields | 4.7k | 25.7k |

Reading:
- **Width is the problem**: fusion alone goes 11k → 29k → 112k for 2 → 4 → 8 resources
  (superlinear, ~x2.5 then x3.9 per doubling), and is 40-50% of the whole proof. This is the
  `Vals (T₂ ++ T₁)` / composite-relabelling cost the AGENTS.md "Scaling" item predicts, and the shape
  of F14 (ac-schnorr, nine components: 129k).
- **State fields are cheap to fuse** (3.1k → 4.7k); the total grows with the coupling's equations
  (ports × state cases), 8k → 26k. Fusing is not the cost there, so a flat-state redesign would not
  help (consistent with the dropped Phase 2 of `fast-proofs.md`).
- Not built (deviations from the plan): `Chain` (depth): a claim's world cannot stack protocols
  inside one claim (pipelines compose proofs instead), so width stands in for depth; `Inv` (F14
  shape): ac-schnorr's `Authenticate.lean` already measures it (129k fusion, 192k total).
- Hand-written ac-core references: the pad only (`ac-otp/Secure.lean`, ~42k).

**Consequence for P1:** the prototype is judged on `Wide4`/`Wide8` fusion first (target: roughly
linear in width, `Wide8` fusion < 15k), then the pad (≤ ~30k total).
