# ac-lang

The language of the AC DSL: what a cryptographer writes to specify resources, protocols, simulators and
security claims in the Abstract Cryptography framework, and the statements of
[`ac-core`](../ac-core) it elaborates to. A specification is a Lean file; every declaration is a command,
elaborated into ordinary definitions and, where the language can prove something itself, theorems.
Nothing is assumed beyond what Lean checks: a claim is a `Prop`.

**Status: v0.1.0, experimental.** The classical language is exercised by the one-time pad
(`ac-otp`) and Schnorr signatures (`ac-schnorr`). The **quantum back-end** (`ACLang/Quantum`) and
**adaptive corruption** (`ACLang/Adaptive`) build and are tested, but no quantum model package exists
yet and adaptive corruption is classical-only: treat both as experimental.

## A specification

```lean
open AcSpec ACLang
model ACClassical.KlPMF              -- the model the specification is read in
variable (G : Type) [AddCommGroup G] [Fintype G] [Nonempty G]

resource KEY (K : Type) where        -- a uniform key, read by Alice and Bob
  interface A : Read => Value K
  interface B : Read => Value K
  state k : K <-$ uniform K
  rule read (i in {A, B}): on i.Read do reply i.Value k

protocol trunc where                 -- each party keeps the first half
  assumes key  : KEY (G × G)
  builds  half : KEY G
  converter keepA at A :=
    on out.Read =>
      k <- key.Read
      reply out.Value k.1
  converter keepB at B :=
    on out.Read =>
      k <- key.Read
      reply out.Value k.1

claim trunc_secure : [ key : KEY (G × G) ] -[ trunc, 0 ]-> key : KEY G
where
  simulator sim := skip
```

`claim` states that the protocol constructs `half` from `key` with error `0` (`trunc_secure.statement`,
a statement of `ac-core`). Claims compose with `;`, `‖`, `^` and `on` in a **pipeline**, whose proof is
generated from the steps' (`pipe_secure.proof …`). `#budget`, `#leakage` and `#strength` report what a
claim trusts, leaks and costs; they never reject a file.

## Documentation

- [`doc/lang.md`](doc/lang.md): the manual, generated from [`doc/lang.lit.md`](doc/lang.lit.md); every
  definition is spliced from the sources and every example is quoted from a test Lean compiles.
- `ACLang.lean`: the module map.
- [`ac-helpers/doc/proving.md`](../ac-helpers/doc/proving.md): proving claims cheaply (the cost of each
  technique, measured).
- `AGENTS.md` and `plans/`: the design decisions, the open items, and the history.

## Building

```
lake build        # or ./build.sh, which shows only diagnostics
./build.sh test   # the tests, and the check that doc/lang.md is not stale
```

## Where it sits

```
ac-core  ←  ac-lang  ←  ac-helpers
                ↖           ↑
                 ac-classical   (and ac-quantum, planned)
```
`ac-core` fixes the security model; `ac-lang` is the language; `ac-helpers` is the proof library;
a model package (`ac-classical`) gives the language its meaning in one model. Each is its own repository.

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
