# Plan: handlers that hold only their footprint

**Status:** probe done 2026-11-13; awaiting the user's choice between 3a and 3b (recommendation: 3b).
Probe files: `../ac-bb84/plans/footprint_core.probe.lean.txt` (the generic theory) and
`../ac-bb84/plans/footprint_3b.probe.lean.txt` (T4's `PA` written in footprint form).

## Why

Gate G1 (`../ac-quantum/plans/`, BB84's `post_secure` route) needs steps of a hybrid resource to commute with a
release: Eve's `Take` and `Look` against Alice's `Get`, in T4 and in BB84's box.

Generated steps read every field when they start (`answerH`) and write every field back when they finish
(`finishH`), including fields they never use. So two handlers that use disjoint fields are not boxes on disjoint
wires, and interchange cannot apply to them. Fixing the field values first (the pinch argument) splits each
handler into preparations, but those come out in different orders. Mathlib's `monoidal` decides only
associators and unitors, not interchange or braidings, so every such equation needs a hand proof.

The user's choice (2026-11-13) was option 3: the language knows which fields each handler uses (its footprint),
and one theorem says that handlers with compatible footprints commute.
- **3a:** keep the generated code, and emit footprints plus a lemma relating each step to its footprint.
- **3b:** generate each handler on its footprint only. The user: "3b is morally right; rewriting earlier
  tooling is fine, unless 3b is way more resource intensive."

## The generic theory (built, `footprint_core.probe.lean.txt`, about 470 lines, no `sorry`, standard axioms)

Model-generic: an SMC with registers. The definitions belong in `Target`, the theorems in ac-helpers.
- `τ A B S : A ⊗ (B ⊗ S) ≅ B ⊗ (A ⊗ S)`, with naturality in each argument, Yang–Baxter (`τ_yb`, from
  Mathlib's) and the hexagon forms.
- `Comm F G` is the statement that `F` then `G` equals `G` then `F`, each keeping its own side.
  - It is symmetric.
  - A map acting on its side alone commutes with everything.
  - `Comm.release`: the form `releaseGap_comm_le` consumes (a release with no question).
- `act m Γ f`: `f` acts on the elements the mask `m` picks, with its side brought to them. The proof that
  disjoint masks commute (`act_comm`) is by recursion, from the case lemmas `comm_own_none` and
  `comm_none_none`.
- `actH mq qf mc Ts f` acts on a hybrid state. Each classical field is `own`, `read` or `none`, and the
  quantum fields are picked by `mq`.
  - A field that is read is looked at by `rd`: the register is moved to the end first, so that the other
    handler's work stays on one side of it, where `case_context` applies. The laws used are the core's six.
  - `actH_comm`: steps whose uses are compatible commute. Compatible means never both owning a field, and
    never one owning a field the other reads; both may read the same field.
- `HRes3`: as `HRes`, plus per-port masks `mc` and `mq`. A handler sees the values of the fields it reads
  and holds the fields it owns, and `res` acts by `actH`.

**Cost (heartbeats, proved once):**

| lemma | heartbeats |
|---|---|
| `actH_comm` | 11.0k |
| `τ_yb` | 2.0k |
| `act_comm` | 1.5k |
| `none_toEnd` | 1.5k |
| `comm_none_none` | 1.4k |
| `comm_read_none` | 1.4k |
| `comm_read_read` | 1.2k |
| `comm_own_none` | 1.1k |
| `Comm.release` | 0.6k |

The whole file elaborates in about 5 s.

## 3b, measured on T4 (`footprint_3b.probe.lean.txt`)

`PA3` and `PAU3` are T4's resources as 3b would generate them. The handlers are the generated ones with the
unused fields removed. The masks:
- `Get`: `x` and `key` owned, `s` read;
- `Take`: `taken` and the wire owned;
- `Look`: `s` read.

| obligation | heartbeats |
|---|---|
| `Take`/`Get` | 0.47k |
| `Take`/ideal `Get` | 0.92k |
| `Look`/`Get` | 0.47k |
| `Look`/ideal `Get` | 0.91k |
| the budget's release form | 0.41k |

Each of the four commutations is one line: `actH_comm _ _ _ _ _ _ rfl rfl _ _`. In the old shape the same
obligation was unfinished, stuck on a preparation-order equation for each field value.

## 3a (analysed, not built: it contains 3b's cost)

With the generated code unchanged, every step still reads and rewrites every field. To use `actH_comm`, 3a
must first show that each step is its footprint step with the other fields pinched. That needs:
- **the bridge**, per handler or generically: the per-field-value β-laws on both sides; lifting footprint
  code to the whole quantum context (`QCode.extend` does suffixes; masks need a permutation); and the
  points moved through `actH`;
- a **new use, "pinched"**, with a lemma that a pinch commutes with a handler owning that field. Two full
  steps of disjoint footprints still pinch each other's owned fields, so `actH_comm` alone does not apply.

So 3a costs the whole generic theory, plus the bridge, plus the pinch lemma, plus a rewrite through the bridge at
every commutation.

## What 3b costs that 3a does not

- **The elaborator.**
  - Compute each handler's footprint: the classical fields it reads and assigns, the quantum fields it names.
  - Generate the handler with the environment restricted to those fields (`handlerQ`, `genReplyCore` already
    work on whatever fields the environment holds).
  - Emit `HRes3` with the masks. Estimate: about 100 to 150 lines.
- **The leaf tooling and `qlayer_secure`.**
  - `Leaf`, `LeafE` and `InterpRun` are stated for `HRes` steps. Either re-prove them for `actH` steps, or
    bridge once: an `HRes3` is `≈` its lifting to an `HRes`, via a `Resource.Hom` whose state map is the
    pinch. That is the same bridge 3a needs, proved once, not per handler.
  - Then re-run `qlayer_secure`. Footprints may make its leaves cheaper: the adversary leaf now splits on
    every field (14 cases, about 2.5k each), and would split on footprint fields only.
- **Meaning.**
  - A step no longer measures fields it does not use. That is equal on every run from `init` (fields
    always hold points), but not as a map.
  - Classical declarations are unaffected.
  - Hybrid converters (`HConv`) can stay as they are until an example needs footprints there.

## Recommendation and next steps (if the user picks 3b)

1. ac-lang `Target`: `τ`, `act`, `actH`, `rd`, `HRes3`. The elaborator computes footprints and emits
   `N.hres : HRes3`. Tests.
2. ac-helpers: the `Comm` theory (above), and the bridge `HRes3 ≈ lifted HRes` for the leaf tooling.
3. ac-bb84: re-run `qlayer_secure`, measure. Then finish T4 (its start bound via the leftover hash lemma)
   and continue to Gate G2.
