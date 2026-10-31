> Scaffolding files named below (`S1Hand`, `W4Comp`, …) were never committed and are not part of the release; the numbers stand.

# Study 1-2-3: cheapest proof technique per statement shape

All numbers: `#count_heartbeats in`, default limit, standard axioms checked (`#print axioms`) on every headline
theorem. Heartbeats are deterministic here: re-running reproduced every figure to the heartbeat (e.g. Wide2 11402/21767,
Pad 45528), so no A/B noise. Run with `lake env lean` plus ac-otp's lib dir appended to LEAN_PATH (ac-otp's `ACOtp.Compose`,
`Run.lean` give `det_norm`/`ac_norm`). No library file touched. No `maxHeartbeats` changes (one `maxRecDepth` in a failing file).
"Hand" = hand-written ac-core terms: the *statement differs* from the generated one in form (same mathematics).

## Shape 2: stateless converter transformation (key truncation)

| technique | total | setup | math | notes |
|---|---|---|---|---|
| G1 `by_coupling` ideal->real kernel (Lang.lean `trunc_holds`) | 12.1k | fusion 6.2k + avail 1.7k | ~4.3k | |
| G2 `by_coupling` reverse (real->ideal, deterministic `pure . fst`) | 12.2k | same | same | no gain: setup dominates |
| H1 hand `Resource.Hom` on `attach` stacks + `ac_norm` (Compose.lean) | 6.5k (6.1k Hom, 0.35k glue+avail) | step 5.4k | init ~0.7k | `ac_unfold` alone does not close, `ac_norm` needed |
| **H3 hand, generic `mapConv f` lemma** (`S2Hand.lean`) | **6.2k once + 0.08k per instance** | | | `trunc` = `mapConv Prod.fst` by rfl; the instance is a one-line term |

Cheapest: H3 (instance ~0.1k after a one-off 6.4k lemma), else H1 (6.5k, half of generated).

## Shape 1: one-time pad (stateful resource + converters + simulator), security + availability

| technique | total | setup | math | notes |
|---|---|---|---|---|
| G `by_coupling` (Bench/Pad.lean, = Lang.lean) | 45.5k | fusion 12.7k | ~33k (normaliser eqs ~9k, coupling ~18k, avail ~4k) | |
| A0 hand as in Secure.lean: HomOn ideal->realF (22.6k) + Hom realF->real (16.3k) + avail from security (2.7k) | 41.8k | ~29k (unfolding) | ~12k | measured piecewise |
| A0' same, availability direct (Available.lean) | 65k | | | direct avail = 26.1k vs 2.7k |
| C5 hand, ideal already flat: Hom ideal->idealF (7.0k) + HomOn flat->flat (11.2k) + realF->real (16.3k) + avail | 37.3k | | | HomOn on the generated-shaped ideal unfolds it twice (10.8k of unfolding); flattening first saves 11% |
| **C6 = C5 with cheaper init in the bookkeeping Hom** (`det_norm; ofKernel_ext; cases u; simp`) | **32.3k** | unfolding ~21k | ~11k | realF_real 16.3k -> 11.1k; init alone was 5.1k -> 1.4k |

Cheapest: C6 (32.3k, -23% vs hand baseline, -29% vs generated). Direction note: the pad needs ideal->real (kernel)
coupling; real->ideal deterministic is impossible with the lazy (or eager) simulator.

## Shape 3: one step over a wide world (sum of n keys), real mathematics, no sorry

Statement (hand): `Constructs (pair of n KEY) sum KEY ...`, right-nested pair, one converter `sum` calling the n keys.
Generated: `Bench/Wide{n}` claim.

| technique | n=2 | n=4 | n=8 | notes |
|---|---|---|---|---|
| (i) `by_coupling`, ideal->real kernel, math sorry (existing benches) | 21.8k | 62.6k | 257.7k (>200k) | fusion alone 11.4k / 28.6k / 112k |
| (i) same with real math (`W2Gen.lean`, change of variables via `bind_comm` + `bind_uniform_equiv`) | 21.9k | not done | not done | math is ~0.1k at n=2; n>=4 needs a 4-fold change of variables, not attempted |
| (i') `by_coupling` real->ideal deterministic (sum), real math (`W{n}GenR.lean`) | 23.4k | 72.8k | **>200k (338k)** | steps close by `simp`; init is a chain of `bind_uniform_equiv` |
| (ii) hand direct `Resource.Hom` real->ideal (`W2Hand.lean`) | 12.5k (step 11.2k, init 1.4k) | **blocked** | **blocked** | `ac_norm` leaves `run .. (subst (fun k => match k ..))` unreduced as soon as a `pair` contains a `pair` (n>=3, right- or left-nested; `W3Hand.lean`, `W4Hand.lean` fail at `rfl`) |
| (iii) two Homs through flat world (`W2Hand.lean`) | 13.8k (10.8k + 2.9k) | blocked | blocked | same unfolding wall; no gain even at n=2 |
| **(iv) composition: binary sum once, then `par`/`seq`/`mono`** (`W4Comp.lean`) | 12.5k | **13.2k** | **14.0k** | base (ii) n=2 12.3k + `cons_any` 0.13k, then per level: `par`+mono ~0.35k, `seq`+mono ~0.33k (n=4); n=8 adds 0.8k. Whole tower ~1.5k. Balanced tree (par of two subtrees, then a binary sum). |
| (v) wide assumption as ONE flat hand resource (product state), `W{n}Flat.lean` | 5.7k | 7.7k | 13.1k | ~linear in n, math included; but a *different statement* (assumption is `KEYS n`, not `pair` of keys) |

Setup/math share (n=2 hand direct): unfolding 11.2k (89%), math 1.4k (11%). Generated: fusion 40-50% of total, rest is equations.
Cheapest for the original statement shape (pair of n keys): (iv). Cheapest overall: (v) at small n, (iv) beyond ~n=6 since its marginal cost is ~1k per level.

## Why the cheapest are cheap

* Shape 2/3(iv): the expensive object is *unfolding a composite world to morphisms* (`ac_norm`: 5-11k per port set, 89% of
  the n=2 proof). (iv) unfolds once, for a 2-component world, and every larger instance is reached by the core's
  `par`/`seq`, which only unify types (0.3-0.4k per node, `by simp` side conditions on `Set.univ` are free). The generic
  lemma (H3) is the same idea: unfold once for a parameter `f`.
* Shape 1: cost = unfold each world once + the pad's own equations. Flatten before `HomOn` (the generated-shaped ideal was
  unfolded twice), and collapse the unit-state bookkeeping in `init` with `det_norm; ofKernel_ext; cases u; simp` (3.7k saved).
* (v): no relays, no `pair` routing; one leaf resource, one converter: `ac_norm` is linear in the number of call sites.

## What shape of generated term each cheapest technique wants (for the ac-lang elaborator)

* **(iv)/H3, composition.** Emit a protocol that is a *tree of binary steps* when its converter is an associative
  combination, each step a claim with: assumption `X.pair Y` (core `pair` of resources), `par`/`comp` of converters
  (`Converter.par`, `.comp`), blockers that are `par` of the leaf blockers and a **vacuous** blocker `vac P Q h`
  (state `𝟙_`, no answers) on the ideal side, simulator vacuous `vac empty E`. Requirements found: blockers must agree
  syntactically at each `seq` joint, so the ideal blocker of step k must be literally `βY.par βY'` of the previous step
  (the emitted blockers should be built by `par` of the same leaf blockers, with `Z` = nested `Interface.empty`);
  one lemma `cons_any` (security + any blocker whose outside face has no ports -> `Constructs`, via
  `Secure.available_of_equiv` and a `Converter.Hom` whose h is `Affine.discard`) covers all levels. Candidate for ac-helpers:
  `vac`, `vacS`, `cons_any`. For truncation: emit the stateless forwarder as `mapConv f` (state `𝟙_`, one call, `ret (det (f . p.2))`).
* **(v)/flat.** Emit a wide `assumes` list as one resource whose state is a right-nested product of the components' states
  (what `fuse_q` computes for a pair) with the components' ports as a nested `KeyH`-style sum, plus a `Resource.Hom`/equivalence
  lemma `pair-of-components ≈ flat` proved once generically (not done here; this is the missing "pair" fusion lemma at core level).
  Converters: a single `.call` chain with explicit ports and `det` accumulators (no regroup relay, no `Parties.tensor`).
* **Pad-like (C6).** Emit the ideal world with a flat state (it already is: simulator draw, message, flag) and the real
  world as `Resource.toConv` of a flat state for the proof; all leaf programs `@[reducible]` and given answer equations.
  Reducible leaves are required (K2).

## Pitfalls found

1. **`ac_norm`/`ac_unfold` fail silently on nested `pair`** (n>=3 keys): goals keep `run R (subst (fun k => ..))` because the
   `subst` argument has been beta/iota-expanded to a lambda and `run_subst` (stated on `subst α.answer`) no longer matches. The
   error appears only at the final `rfl`. Works for the pad because its pair has two leaves.
2. **Carrier mismatch blocks simp lemmas**: after `det_norm` the sums live at `(𝟙_ KlPMF ⊗ of G).carrier`, not `PUnit × G`;
   a `simp` lemma stated with `PUnit` never fires ("unused simp arg"). Close such goals with `exact`/`refine ... .trans` terms
   (default transparency), or state the lemma at the carrier type; `c : (𝟙_ KlPMF).carrier` as argument also fails matching.
3. **Generated state order is reversed**: the fused real state of `a1 + a2` is `(k2, k1, ())`; a coupling written in
   declaration order gives `k2 + k1` goals. Also `PUnit.{1}` after `open ACClassical.KlPMF` mis-parses; use `Unit`.
4. **by_coupling cost is superlinear in width**: reverse-coupling total 23k -> 73k -> 338k (n=2,4,8), the math part is not the
   cause (n=2 math ~0.1k).
5. A **unit-bookkeeping `init`** (`hom_ext; simp`) cost 5.1k; the same via `det_norm`+`ofKernel_ext`+`cases u` costs 1.4k.
6. `ac_unfold` without `det_norm` between layers does not close leaf-program steps (use `ac_norm`).
7. HomOn computes `step_I` and `step` separately: 4.6k + 6.2k of unfolding on the pad's ideal; avoid by flattening first.

## Not measured / open

* Wide n=4, 8 by `by_coupling` ideal->real with real math (needs a 3/7-fold change of variables); sorry-math figures from the
  existing benches are quoted instead. Wide hand (ii)/(iii) for n=4, 8: blocked (pitfall 1). (iii)-style local flattening of
  nested pairs via a generic `pair ≈ flat` lemma: not attempted.
* (iv) was done on the balanced tree only (not the linear `frame` chain).
* The (iv)/(v) statements are not the generated `sum_secure.statement`; bridging them is not done.
* Availability for the hand proofs is included (from security); for generated it is inside `by_coupling`.

Files here: `S2Gen/S2Hand` (shape 2), `S1Hand` (shape 1), `W{2,4,8}GenR`, `W2Gen`, `W2Hand`, `W3Hand`/`W4Hand` (failing,
kept as evidence), `W4Comp` (n=2,4,8 by composition), `W{2,4,8}Flat`. Generators were in the scratchpad (genhand/gengen/genflat.py).
