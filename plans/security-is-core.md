# Plan: one notion of security, ac-core's

**Status:** landed (2026-10-23) except subtask 7, deferred until an example needs it. **Priority:** highest; the user called it "VERY important". It comes before
`vcvio-cost.md`, whose cost models plug into what this plan builds.
**Owner:** Claude (session budget-leakage-security-api). Mark subtasks `[~] (who, date)` when started and `[x] (commit)` when landed.

## The rule

> The only notion of security is ac-core's: ε-2-cells of coPara, i.e. `AC.Secure`, `AC.Available`,
> `AC.ConstructsAgainst` (`AC.Constructs` when the class is every distinguisher),
> `AC.AdvConstructsAgainst` (`AC.AdvConstructs` at HLM's availability class) and
> `AC.UCAdaptiveConstructs`, against a class of distinguishers `𝒟`. A package that states
> security any other way is doing the opposite of what the core exists for. (User, 2026-10-22.)

Errors (`AC.Err P := Distinguisher P → ℝ`) are real-valued functions, and ac-lang may compute with
them and bound them. A bound on an error is never itself a security statement. Every theorem a user
reads as "X is secure" or "this assumption holds" concludes one of the constants above.

## What is wrong today

Claims are fine: they elaborate to `AC.Constructs` or `AC.AdvConstructs` with exact composite errors
(`Elab/Claim.lean`, `Elab/Pipeline.lean`). The cost layer added on 2026-10-22 is not:

- **V1.** `strength c in M` declares `c.strength : Strength M εs f` (`Editor/Strength.lean`,
  `declareStrength`). `ACLang.Strength M ε f := ∀ b D, M.Within D b → ε D ≤ f b`
  (`Target/Cost/Defs.lean`). This is computational security stated in ac-lang's own terms.
- **V2.** Only the security error is bounded; availability never is.
- **V3.** A computational assumption is discharged by `@[discharges a] theorem … : Strength M eps f`
  (`Editor/Budget.lean`). "X and Y are indistinguishable within budget `b`" is again ac-lang's
  notion, not an ε-2-cell.
- **V4.** The cost classes `{D | M.Within D b}` never appear as ac-core distinguisher classes, and
  `Overhead M α t` restates the closure hypotheses of `ConstructsAgainst.seq`/`par`
  (`ac-core/AC/Security/Compose.lean`) under another name. ac-core §6 (restricted distinguishers)
  is used by no package.
- **V5.** The manual (`doc/lang.lit.md` §11, "How strong a claim is") teaches `Strength` as the
  meaning of a claim's strength.

## The design

Route **R1** (primary): claims stay proved against every distinguisher with exact errors, which is
sound because a computational step's error is the advantage of an explicit reduction. The
computational statement is then obtained **inside ac-core** by restricting to a class, with
`AC.ConstructsAgainst.mono`:

```
c.strength : ∀ b, AC.ConstructsAgainst (M.cls b) (M.cls b) R π F βR βF σ
                    (fun _ => fa b) (fun _ => fs b)
```

where `M.cls b : Set (Distinguisher P) := {D | M.Within D b}` is ac-core's `𝒟` of §6. The error
algebra (sums, absorption, `pow`) becomes the proof of the two `hεa`/`hεs` arguments of `mono`, and
nothing else.

Route **R2** (later, subtask 7): steps proved only against a class, composed by ac-core's
`ConstructsAgainst.seq`/`par` directly, with their closure hypotheses discharged by overhead facts.

## Subtasks

- [x] (fe196ae) **1. Classes.** In `Target/Cost/Defs.lean`: `CostModel.cls M b : Set (Distinguisher P)`, and
  `Overhead` restated through it. Keep the definition, but add `Overhead.mem`: `D ∈ M.cls b →
  α.comp D ∈ M.cls (t b)`, which is literally the shape of `seq`'s `cs`/`ca` and `par`'s
  hypotheses. Docstrings say that a class is ac-core's `𝒟` and an overhead is a closure hypothesis.
  *Done when* it builds and the module header says so.
- [x] (fe196ae) **2. Demote `Strength`.** Rename it `ErrBound` (or keep the name, but make it internal). Its
  docstring: "a bound on an error over the classes of `M`; not a security statement". The lemmas of
  `Target/Cost/Basic.lean` stay, as error algebra. *Done when* no user-facing command or doc calls it
  "strength" or "security".
- [x] (fe196ae) **3. `c.strength` is an ac-core statement.** `declareStrength` builds
  `∀ b, AC.ConstructsAgainst (M.cls b) (M.cls b) … (fun _ => fa b) (fun _ => fs b)` from the claim's
  proof, by `AC.ConstructsAgainst.mono`, with `fa` and `fs` from the existing walk. The availability
  error goes through the same walk (fixes V2). Owed facts stay hypotheses, as today. *Done when*
  `#check @c.strength` in the tests shows `AC.ConstructsAgainst` and the `#guard_msgs` outputs are
  updated.
- [x] (fe196ae) **4. Assumptions as ε-2-cells.** `@[discharges a]` accepts a theorem concluding
  `∀ b, AC.Secure (M.cls b) X (Converter.id _) Y (Converter.id _) (fun _ => f b)`: `Y` is `X`'s ideal,
  with the identity protocol and simulator. Prove once `secure_id_iff : AC.Secure 𝒟 X id Y id (fun _ =>
  c) ↔ ∀ D ∈ 𝒟, eps D ≤ c` (by `sysq`; mind the argument order of `dist`), so the walk can use it.
  Reject, with a message, a discharge that concludes anything else. *Done when* the budget test
  discharges an assumption this way and the old form is rejected.
- [x] (fe196ae) **5. Adaptive claims.** The ac-core side is done (agreed with the user, 2026-10-22):
  `AC.AdvConstructs` is now `AC.AdvConstructsAgainst` at HLM's availability class, and
  `AC.AdvConstructs.restrict h 𝒟 ha hs` gives
  `AdvConstructsAgainst (respecting ℓ (· = ∅) Z ∩ 𝒟 Z) (𝔄.restrict 𝒟) … εa' εs'` from bounds on `𝒟`
  alone. For an adaptive claim, `c.strength` is
  `∀ b, AC.AdvConstructsAgainst (… ∩ M.cls b Z) (𝔄.restrict (M.cls b)) … (fun _ _ => fa b) (fun _ _ =>
  fs b)`, by `restrict` (so `M.cls b` must be a `DClass`: one class per adversarial interface). The
  error walk runs per honest set `X`. *Done when* `strength` works for an adaptive test claim.
  `uc` claims (`UCAdaptiveConstructs`) still fix their classes: document them as unsupported.
- [x] (fe196ae) **6. A guard, so this cannot regress.** Every theorem ac-lang *declares* (claim proofs,
  `c.strength`, the programmed readings) is checked at declaration to conclude, after its binders,
  one of the ac-core constants of the rule. On anything else it raises an internal error naming the
  declaration. Add one test per declaring command. *Done when* a deliberately wrong declaration in a
  test is rejected, checked with `#guard_msgs`.
- [x] *(closed 2026-11-03: the combinators landed; the `within M` syntax and the automatic fold are dropped, user decision)* **7. R2: steps against classes.** A pipeline step whose proof is a `ConstructsAgainst 𝒟a 𝒟s …`
  with non-trivial classes composes through `AC.ConstructsAgainst.seq`/`par`, with `ca`/`cs`
  discharged from `@[overhead]` facts via `Overhead.mem`. This is what a VCVio-proved step will need.
  *Done when* a test pipeline composes a step proved only against `M.cls`.
  *Deferred:* no example needs it until a VCVio-proved step exists (`vcvio-cost.md` subtask 8;
  rule 6), and it needs new claim syntax. **Question for the user** when it comes up: how is such a
  step written — e.g. `claim c : R -[ π, e ]-> T within M`, whose statement is
  `∀ b, ConstructsAgainst (M.cls b) (M.cls b) … (fun _ => e b)` with `e : M.Budget → ℝ`? Its `seq`
  needs the first step at two budgets (availability at `ta b`, security at `ts b`), which a
  `ConstructsAgainst` built from two instances of `∀ b, …` provides.
- [x] (fe196ae) **8. Docs.** Manual §11 rewritten: a claim's strength is the claim against the distinguishers
  within a budget, an ac-core statement; the bound printed by `#strength` is its error. Splice
  `c.strength`'s type, not `Strength`. Update `AGENTS.md` (the rule goes under Constraints). *Done
  when* `./build.sh test` passes, doc check included.

**Subtask 7, as landed (2026-11-02).** The mathematics is three theorems in `Target/Cost/Basic.lean`:
`constructsAgainst_seq_within`, `constructsAgainst_par_within`, `constructsAgainst_retarget_within`. Each takes
the steps as `∀ b, ConstructsAgainst (M.cls b) (M.cls b) …` (what `c.strength` gives) and the `Overhead` of the
converters the core's `seq`/`par`/`retarget` absorb, and concludes at `b` with each step's errors at the budget the
overhead sends `b` to (availability and security taken at their own budgets: the two fields of a
`ConstructsAgainst`). Tested on `relay_secure ; pass_secure` and `relay_secure ‖ relay_secure` in the trivial model
(`ACLangTest/Lang/Within.lean`). **Dropped (user, 2026-11-03):** the claim syntax (`within M`) and the fold that finds the overheads
(`findFact`) and chains `retarget`/`seq`/`par`/`congr_block` itself. No example needs it (Schnorr's steps are proved
for every distinguisher, `euf` entering as an assumption), and by hand each overhead is one `@[overhead]` chain
(`overhead_vcv`, `presWithin_*`) per absorbed converter.

**A test of whether `within M` is needed (2026-11-03, `ac-classical/ACClassicalTest/VCVio/Lock.lean`): it is not.**
A PIN lock (`LOCK`: Eve guesses a secret; `LOCKIDEAL`: every guess fails) holds only within a budget: `not_universal`
(two questions tell them apart for certain over `ZMod 2`) and `lock_vcv` (within `q`, the gap is `q/|F|`, proved by a
sum over PINs, `sum_le`). A pipeline over it (`lock_secure ; serve_secure`) is nevertheless written and priced by the
existing route: `assumption guess : eps := LOCK ~[eps] LOCKIDEAL` (the claim is a universal statement with a symbolic
error), `@[discharges guess] guess_vcv`, then `#strength` gives `b ↦ 2b/|F|` (the 2: the service opens the lock twice
per use; 19 bits at 2^20 queries over 2^40), and `stack_secure.strength` is the within-budget composite. By hand the
same composite is `constructsAgainst_seq_within` after `_retarget_within`, with the overheads as hypotheses. So `within M`
would only save declaring the assumption; it adds no expressive power, here or in Schnorr. What it would not cover either
is a *simulator that depends on the budget* (`∀ b, ∃ σ`), which is where a budget-keyed claim would be new.

## Not in scope

- The cost models themselves (time, VCVio): `vcvio-cost.md`.
- Per-port query budgets (already pending in `AGENTS.md`); they are a richer `Budget`, which this
  plan does not change.

## Checking

`./build.sh test`, then `../ac-core/scripts/stack.sh`. After subtask 6, `grep -rn "Strength" ACLang`
should find only the internal error algebra.

## As landed

- `ErrBound M ε f := ∀ b, ∀ D ∈ M.cls b, ε D ≤ f b` (renamed from `Strength`; the `errBound_*`
  lemmas). `Overhead` is stated through `M.cls`; `Overhead.mem`.
- `c.strength : ∀ xs, (claim : c.statement xs)?, owed…, ∀ b, AC.ConstructsAgainst (M.cls b) (M.cls b)
  … (fun _ => fa b) (fun _ => fs b)` by `constructs_within` (`constructsAgainst_within` when the
  claim has classes of its own, intersected with `M.cls b`). The claim is a hypothesis unless a
  `sorry`-free proof of it is in scope (`claimProof`, through a pipeline's `c.proof` and its steps).
- Adaptive: `∀ b, AC.AdvConstructsAgainst (respecting ℓ (· = ∅) Z ∩ M.cls b) (𝔄.restrict fun _ =>
  M.cls b) … (fun X _ => fa X b) (fun X _ => fs X b)` by `advConstructs_within`; what is owed at an
  honest set becomes a hypothesis `∀ X, …` (`boundErrors`).
- Discharges conclude `AC.Secure 𝒟 X id Y id ε`, with `X`, `Y` the assumption's resources
  (`checkDischarge`); the walk reads `∀ b, Secure (M.cls b) …` (`errBound_of_secure`) before ones
  against every distinguisher (`errBound_of_secure_univ`), through `secure_id_iff`.
- The guard `checkSecurity`: claim statements, pipeline proofs, programmed readings (in `sealed`)
  and `c.strength` (in `declareStrength`). Lemmas about converters (`≈`, `Transparent`, `AsksPer`)
  are facts, not security statements, and are not guarded.
