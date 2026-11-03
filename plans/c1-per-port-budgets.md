# C1: per-port budgets, design spike (2026-11-02)

**Verdict: feasible without touching ac-core; the generic layer is proved (`plans/spike/PerPort.lean`, 156 lines,
no `sorry`, first-time compile of the key lemma).** C2 (the refactor) awaits the user's decision.

## The design that was proved

- **Count per port.** `Prog.AsksAt p b`: on every path `p` asks at most `b i` questions at port `i`
  (`spend b i` takes one from the budget at `i`). Mirrors `Prog.Asks`.
- **A converter's certificate is a matrix.** `α.AsksMat M` (`α : Converter P Q`, `M : Q.Port → P.Port → ℕ`):
  answering a question at outer port `j` asks at most `M j i` at inner port `i`.
- **Substitution acts by the matrix** (`asksAt_subst`): `p` asking `b j` at each `j`, each answered by a program
  within `M j`, asks `act M b i = ∑ j, b j * M j i` at `i`. The only new arithmetic is `act_spend`
  (`M j i + act M (spend b j) i = act M b i`).
- **Matrices of the building blocks:** `id`, `relay`: unit rows (`Prog.one`); `comp`: the product
  `∑ q, Mb k q * Ma q i` (`asksMat_comp`); `parL`, `parR`: **block-diagonal, exact** (`asksMat_parL/parR`), no `max`.
  A world asks nothing (its programs are over the empty interface).
- **The core is untouched.** `ConstructsAgainst.seq/par` take the closure conditions `ca`, `cs` on classes of
  distinguishers; a class `M.cls b : Set (Distinguisher P)` is one whatever `b` is. Only `CostModel` (ac-lang)
  changes: `Budget : Interface C → Type`, `Within : Distinguisher P → Budget P → Prop`,
  `Overhead α (t : Budget Q → Budget P)`; for counting, `t = act M`.

## What the spike did not do (the C2 work, estimated)

1. **VCVio layer** (`ac-classical`, `Absorb`/`Pres`/`Cost`, ~250 lines): the glue lemma by the same induction with
   `IsQueryBound` of a vector budget (VCVio has `isQueryBound_bind`, `IsPerIndexQueryBound`, `simulateQ_run_of_step`);
   a port of `glueRun_isQueryBoundP`, `presWithin_*` with matrices.
2. **Finite ports.** `act` sums over `Q.Port`: generated tag inductives and `Interface.sum/pow` need `Fintype`
   (ac-lang must derive it; `fleet ^ t` has a symbolic `Fin t`).
3. **Certificates and `#strength`.** Generated converters' certificates become matrices over tags; the
   `@[overhead]` search composes matrices symbolically and `#strength` must evaluate `act` over nested sum
   ports to print a figure per named port (`q_H`, `q_S`). This is the largest risk (editor, 765 lines).
4. **Syntax:** `#strength c in M at q_H := .., q_S := ..`; the user names budgets by tag.

## What it buys (estimate, not measured)

The factor `4` of `4*b` on Schnorr's channel is `max 2 1 * max 2 1` of `par` (alice and bob ask 2 each); exact it is
`2`: the error terms are quadratic in the query count, so about +2 bits (28 -> ~30) at 2^64. Separate `q_H`, `q_S`
sharpen the Pointcheval-Stern terms a little more. Beyond bits: the figure stops overstating `par`.

## Cheaper alternative (fallback): DONE 2026-11-02

Keep the scalar `Budget` and tighten `par` alone, by counting only the asks on one half (`Eff.AsksOnly`,
`ACLang/Adaptive/Transparent.lean`). It gets the exact `par` without matrices, `Fintype`, or a new `#strength`;
it does not give separate `q_H`/`q_S`. R2's combinators (`within`) need only a generic `Budget`; the `within M` syntax was dropped.

**Outcome (2026-11-02, the user chose the fallback):** `par` is exact. ac-lang: `Prog.CallsOnly`, `asks_subst_on`
(substitution for a program calling only some ports), `asksPer_par : (α.par β).AsksPer (max k l)`. ac-classical:
`glueRun_isQueryBoundP_on`, `allQueriesSatisfy_embedRV`, `presWithin_par`. `#strength`'s fact search tries facts about the
goal's converter as written first (`par` unfolds to a stack, whose fact would charge `max k 1 * max l 1`). Schnorr's channel:
`4 * b` -> `2 * b`, 28 -> 29.5 bits at 2^64 queries (2^-79 -> 2^-80.5 at 2^30): +1.5 bits, less than the +2 estimated.
Per-port budgets stay unbuilt; the spike is `plans/spike/PerPort.lean`.
