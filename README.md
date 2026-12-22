# ac-lang

The language of the AC DSL: what a cryptographer writes to specify resources, protocols, simulators and
security claims in the Abstract Cryptography framework, and the statements of
[`ac-core`](../ac-core) it elaborates to. A specification is a Lean file; every declaration is a command,
elaborated into ordinary definitions and, where the language can prove something itself, theorems.
Nothing is assumed beyond what Lean checks: a claim is a `Prop`.

**Status: v0.1.0, experimental.** The classical language is exercised by shared model-generic
resources ([`ac-std`](../ac-std)), the one-time pad ([`ac-otp`](../ac-otp)) and Schnorr signatures
([`ac-schnorr`](../ac-schnorr)); the **quantum back-end** (`ACLang/Quantum`) by [`ac-qkd`](../ac-qkd)
and BB84 ([`ac-bb84`](../ac-bb84)), read in [`ac-quantum`](../ac-quantum).
**Adaptive corruption** (`ACLang/Adaptive`) builds and is tested, but is classical-only: treat it as
experimental.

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
- The examples, each a specification you can read before its proof: [`ac-otp`](../ac-otp),
  [`ac-schnorr`](../ac-schnorr), [`ac-bb84`](../ac-bb84).
- `AGENTS.md`: the design decisions and the open items.

## Building

```
./build.sh        # fetches Mathlib's cache on first run, shows only diagnostics
./build.sh test   # the tests, and the check that doc/lang.md is not stale
```

If you run `lake build` directly or open the repository in an editor before building, run
`lake exe cache get` first so Lake does not compile Mathlib from source.

## Where it sits

```
Core & language:   ac-core  ←  ac-lang
Shared resources:  ac-lang  ←  ac-std
Models:            ac-lang  ←  ac-classical  ←  ac-quantum
QKD library:       {ac-std, ac-quantum}      ←  ac-qkd
Protocols:         {ac-std, ac-classical}    ←  ac-otp (model C),  ac-schnorr
                   {ac-qkd, ac-otp}          ←  ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; `ac-std` holds shared model-generic
resources; a model package gives the language its meaning (`ac-classical`: probability, `PMF`;
`ac-quantum`: quantum channels, physlib); `ac-qkd` holds reusable QKD building blocks; `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples (`ac-bb84` also composes with `ac-otp` to build
`ACStd.SEC_ABORT`). Each is its own repository; clone them side by side (the `path`s in
`lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0 + Open-Weight AI Training License (`LicenseRef-A2OW-1.0`), see [`LICENSE`](LICENSE).
