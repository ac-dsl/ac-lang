# Plan: the classical cost model, from VCVio

**Status:** subtasks 1–8 landed; 9 (docs) with this commit. Subtasks 1–6 landed (2026-10-23, Claude; ac-classical `b6f80d5`, `a9e6acb`; ac-lang
`a12ee34`/`77c9f55`); 7 is replaced by an RO-free test and Schnorr's discharge (`../ac-schnorr`), 8–9
in progress. **Depends on:** `security-is-core.md` subtasks 1–4, before subtasks 5–8
here; subtasks 1–4 here can start now. **Touches:** mostly `../ac-classical`, plus small hooks in
ac-lang. **Owner:** unassigned. Mark subtasks `[~] (who, date)` / `[x] (commit)`.

## Decided

- **The classical cost model is taken from VCVio** (user, 2026-10-22), which AC_DSL already
  integrated. VCVio's tag `v4.34.0` is built on Mathlib `v4.34.0`, the stack's pin. AC_DSL's
  manifest has both, and its Mathlib commit `5ed2965` is ac-core's.
- **Cost is a property of how a distinguisher is written, not of the model's morphisms.** The model
  stays `ACClassical.KlPMF`. **Do not build a costed Kleisli model** (`X → PMF (Y × Cost)`): there a
  map `X ⟶ 𝟙` is any `X → PMF Cost`, so the unit is not terminal and `AC.Affine.discard_unique`
  fails. It would not be an `AC.Model`. (This replaces the route sketched in ac-lang's earlier plan.)
- **Efficient distinguishers form a class, in ac-core's sense** (§6, and `security-is-core.md`):
  `D ∈ M.cls b` iff `D ≈ denProg D'` for a VCVio program `D'` within budget `b`. This is AC_DSL's
  design (its `core-vcvio-division`, D-35): bounds are stated for VCVio-written distinguishers, and
  the class is closed under the core's absorptions because absorbing commutes with denoting.

**Decided with the user (2026-10-23):**
- **Questions 1–3 answered**: worst-case query counts, one total `ℕ` budget (per-port budgets need
  ac-lang's `CostModel` to have them first); VCVio lives in ac-classical, under `ACClassical/VCVio/`,
  its own root; distinguishers not written in VCVio are in no class.
- **No numeric bound on a computational assumption.** VCVio charges only for queries, so pure Lean
  code is free: a distinguisher brute-forces a discrete logarithm with two queries, and a discharge
  `Secure (cls q) DLOG id DLOGIDEAL id (f q)` with `f q < 1` is *false*. It is never stated or
  assumed. A computational claim's bound is a reduction's: in terms of a *defined* quantity (the best
  advantage of an explicit reduction within the budget). Bits are displayed relative to a declared
  estimate of the best attack (`@[conjecture]`, display only, never in a theorem).

**How it was built (differs from the subtasks below).**
- *No `Pres` of interfaces*: in `KlPMF` every object is a type, so every interface is a VCVio spec
  (`qspec P`, one index per port and question).
- *Observational, not contextual*: `Within D q := ∃ D', D'.IsQueryBoundP isAsk q ∧ ∀ W,
  obs (W.comp D) = accept W D'`. A distinguisher is only ever observed, and closure under absorption
  needs only associativity (`overhead_vcv`).
- *No VCVio converter type*: a core converter is *presented* by VCVio code (`Pres`: its state as
  values, its answers as programs, run against any resource). Absorption is `glue`, a substitution
  written by recursion (not `simulateQ`), with `accept_glue` and the `k * n` question bound.
- *Overheads through `PresWithin α k`*, closed under `comp`, `parL`, `parR`, relays, `id`, generated
  converters (`presWithin_conv`, from ac-lang's new `N.askCode : handler.AsksPer k`) and generated
  resources (`resPres_res`, `resPres_unsum`). `#strength`'s fact search tries `@[overhead]` facts in
  name order and opens all of a theorem's binders, so facts have specific conclusions and no `∀`
  hypotheses (hence `CIface.Handler.AsksPer`).

## What VCVio provides (`v4.34.0`, read in `../AC_DSL/.lake/packages/VCVio`)

| Need | VCVio |
|---|---|
| programs | `OracleComp spec α`, `ProbComp`; coins are `unifSpec` queries |
| queries, counted | `IsQueryBound`, `IsQueryBoundP` (a predicate picks which queries count), `IsPerIndexQueryBound` (per port: this is ac-lang's pending "per-port budgets") — `VCVio/OracleComp/QueryTracking/` |
| weighted cost | `CostModel spec ω` (a cost per query, `ω` any ordered `AddCommMonoid`), `costDist`, `WorstCaseCostBound`, `ExpectedCostBound` — `QueryTracking/CostModel.lean`, `WriterCost.lean` |
| bounds through simulation | `IsQueryBoundP.simulateQ_run_of_step` (used by AC_DSL's `Conv.glue_isQueryBoundP`) |
| reductions with cost | `SecurityGame.ReductionWithCost`, `EfficientFor` — `CryptoFoundations/Asymptotics/ReductionCost.lean` |
| polynomial time | `OracleComp.Complexity.IsOraclePPTBy` (backend-relative, with PolyFun) — `CryptoFoundations/Asymptotics/ComputationalComplexity.lean`, `VCVioComplexity/` |

**On "time".** VCVio does not charge for pure Lean code inside an `OracleComp`; nobody can for
arbitrary Lean functions. Concrete time is a weighted cost on queries, where the primitives (group
operations, hash or PRG evaluations) are oracles that charge their cost. Polynomial time is
`IsOraclePPTBy`, which is asymptotic and needs the security-parameter layer that does not exist yet
(ac-core §9).

## Reference code to port (not copy: it targets the old core)

- `../AC_DSL/AcDsl/Classical/Bridge/Denotation.lean`: `toPMF`, `Pres` (an interface presented by
  an `OracleSpec`), `denProg` (a coin is a `case` on a uniform draw; a query is a `call`, then a
  `case` on the answer), soundness.
- `../AC_DSL/AcDsl/Classical/Bridge/Absorb.lean`: `adv_glue_denProg`, where absorbing commutes with
  denoting.
- `../AC_DSL/AcDsl/Classical/QueryBound.lean`: `Conv.glue_isQueryBoundP`, where query bounds
  survive absorption.
- `../AC_DSL/AcDsl/Classical/System.lean`: VCVio converters (`Conv`, `glue`).
- `../AC_Schnorr/AcSchnorr/Security.lean`: `security_dlog`, the only concrete-security result in
  the old repos, query-bounded.

## Subtasks

- [x] **1. Dependency.** (`b6f80d5`; 23 s → 29 s clean) `../ac-classical/lakefile.toml` requires VCVio
  (`git = "https://github.com/Verified-zkEVM/VCV-io"`, `rev = "v4.34.0"`). Check: the shared
  `packagesDir` still resolves one Mathlib for the whole stack; record ac-classical's clean build time
  before and after in its `AGENTS.md`. *Done when* ac-classical builds a file importing
  `VCVio.OracleComp.QueryTracking.CostModel`, and `../ac-core/scripts/stack.sh` is green.
- [x] **2. Denotation** (`a9e6acb`: `denProg`, `denDist`, `obs_denDist`, `runV`) (`ACClassical/VCVio/Denotation.lean`): `Pres`, `denProg`, `denConv` onto
  ac-core's `Prog` and `Converter` over `KlPMF`, with soundness: a VCVio distinguisher's acceptance
  probability against a VCVio resource is `AC.obs` of the denotations. *Done when* soundness is
  proved with the standard axioms.
- [x] **3. Absorbing commutes with denoting** (`a9e6acb`: `accept_glue`, observationally) (`ACClassical/VCVio/Absorb.lean`):
  `(denConv α).comp (denProg D) ≈ denProg (α.glue D)`, as `≈` rather than equal advantages, so that
  it is a statement in `Sys C`. *Done when* proved.
- [x] **4. `Eff` is VCVio code** (`a9e6acb`: `Eff.toV`, `runV_toV`, `presConv`): `Eff.toOracleComp`, with `denProg (e.toOracleComp) = e.toProg`
  (the "VCVio bridge, proved once by induction", ac-lang `AGENTS.md`). Then every converter ac-lang
  generates is a denoted VCVio converter. *Done when* proved, and a generated test converter is
  shown to be a `denConv`.
- [x] **5. Cost models** (`a9e6acb`: `vcvQueries` only; weighted cost not needed yet) (`ACClassical/VCVio/Cost.lean`), as `ACLang.CostModel KlPMF`:
  `vcvQueries` (`Budget` = per-port counts, `Within` from `IsPerIndexQueryBound`) and `vcvCost cm`
  (`Budget` = `ω`, `Within` from `WorstCaseCostBound`), each `Within D b := ∃ D', denProg D' ≈ D ∧
  bound D' b`. Prove that `cls b` is closed under `≈`. *Done when* both are defined, with `mono`.
- [x] **6. Overheads** (`a9e6acb`: `overhead_vcv`, `presWithin_*`): `Overhead (denConv α) t` from VCVio's simulation bounds (subtask 3, then
  `simulateQ_run_of_step`), tagged `@[overhead]`. Generated converters get theirs through subtask 4;
  they replace or extend ac-lang's `certifyAsks` for these models. *Done when* `#strength` on a test
  claim in `vcvQueries` has no owed overhead.
- [x] **7. Assumptions from VCVio games.** (`../ac-schnorr` `0ca17d5`: `euf_vcv`, Schnorr's EUF-CMA through Pointcheval–Stern; the games layer is ac-classical's `ACClassical.VCVio.Game`, `5aaa8e1`) A VCVio advantage bound packaged in
  `security-is-core.md`'s assumption form, `∀ b, AC.Secure (M.cls b) X id Y id (fun _ => f b)`. Do one
  (a PRG, or DLog after `security_dlog`) in `ACClassicalTest`. *Done when* it is tagged
  `@[discharges]` and accepted.
- [x] **8. End to end** (`../ac-schnorr` `0ca17d5`: `sign_then_verify_secure.strength` against `vcvQueries`, 28 bits at 2^64 queries under the Pollard-rho conjecture): a claim using that assumption whose `c.strength` is an
  `AC.ConstructsAgainst` against `vcvCost`'s classes. The computational pad of `../ac-otp` is the
  intended example. *Done when* that builds under the default heartbeat limit.
- [x] **9. Docs** (module headers, both `AGENTS.md`): ac-classical's module headers and `AGENTS.md` say what each cost model means, and
  the ac-lang manual's §11 example uses one. Update both `AGENTS.md` (ac-lang's "A cost model"
  bullet). *Done when* `./build.sh test` passes.

## Questions for the user (ask; do not decide alone)

1. **Which time** for concrete bounds: worst-case weighted cost (`WorstCaseCostBound`, the default
   proposed here), expected cost (`ExpectedCostBound`), or wait for `IsOraclePPTBy` and asymptotics?
2. **Where VCVio lives**: in ac-classical as planned, or a separate package, so that the bare model
   stays light? Note that `ACClassical.KlPMF` already imports `ACLang.Target.Classical` (an ac-otp
   finding).
3. **Distinguishers outside VCVio** are in no budget class: the classes contain only denotations of
   VCVio programs, up to `≈`. This is AC_DSL's choice; confirm it is acceptable for the paper.

## Checking

`./build.sh test` in ac-classical and ac-lang, then `../ac-core/scripts/stack.sh`.
