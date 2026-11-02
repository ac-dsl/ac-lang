# A language for Abstract Cryptography

*A literate account of `ac-lang`.*

`ac-lang` is the language of the AC DSL: what a cryptographer writes — resources, protocols,
simulators, claims — and the statements of `ac-core` it elaborates to. A specification is a Lean
file; each declaration of the language is a command, elaborated into ordinary Lean definitions and,
where the language can prove something itself, theorems. Nothing is assumed beyond what Lean
checks: a claim is a `Prop`, proved or not like any other.

Every definition below is **spliced verbatim from the Lean sources**, and every example is
**quoted from a test file that Lean compiles** (`ACLangTest`), by ac-core's `scripts/literate.py`.
A renamed declaration or a moved example breaks the generator, and `--check` fails when this file
is stale. The categorical model — systems, `≈`, constructions, adaptive corruption — is `ac-core`'s,
documented in its own `doc/core.md`; this document refers to its definitions by name.

**Plan.**

| § | Content |
|---|---|
| 1 | A specification, and the model it is written in |
| 2 | Resources: machines with ports |
| 3 | Bodies: statements, guards, draws, algorithms |
| 4 | Protocols, blocking converters, systems |
| 5 | Assumptions and claims |
| 6 | Pipelines: claims proved by construction |
| 7 | Quantum data |
| 8 | Adaptive corruption |
| 9 | Proving things about a specification |
| 10 | The editor: panels, statuses, the budget, leakage, navigation, the printer |
| 11 | How strong a claim is: cost models and concrete bounds |
| 12 | Every static check |

---

## §1 A specification, and its model

A specification says `open AcSpec` — the language's words are scoped there, and nothing leaks into
ordinary Lean — and names its **model** with `model M`: the symmetric monoidal category its systems
compute in. `M` may be a constant (the classical model of `ac-classical`, the quantum one of
`ac-quantum`) or a variable, for a specification written once for every model.

A model says once which Lean types it can hold, and how it draws uniformly:

{{decl ACLang.Classical}}

{{decl ACLang.CanHold}}

The classical model holds every type, a quantum one only finite types. Generated code records only
the proposition `CanHold M τ`, so every register a specification uses is the model's own. When a
specification holds a type the model cannot hold, elaboration fails on `CanHold M τ`. **The model's
instances are read off the declaration**: every type a declaration holds that mentions one of its
parameters becomes an instance argument (`CanHold M τ`), as does `Fintype`/`Nonempty` for a
parameter drawn uniformly and `DecidableEq` for one used as a table key.

The commands:

| command | declares |
|---|---|
| `resource N where …` | a machine: interfaces, state, rules |
| `resource N := M with …` | `M`, with some rules replaced |
| `resource N := π on [ … ]` | a system: the protocol `π` run on what it assumes |
| `scheme S where …` | a primitive's types and algorithms |
| `protocol π where …` | what `π` assumes and builds, and one converter per party |
| `protocol p := pipeline` | a protocol assembled from claims |
| `blocking b for E of R := …` | what stands in for `R`'s adversary when nobody attacks |
| `assumption a : eps := X ~[eps] Y` | the error between two resources |
| `claim c : R -[ π, e ]-> T against … where …` | `π` builds `T` from `R` |

**Few words are reserved.** A command's head is a keyword only at the start of a command, the words
that begin an item or a statement only there, and the words inside a declaration (`via`, `of`,
`skip`, …) only where they stand.

---

## §2 Resources

A resource is a machine with ports: an honest face per party, `A`, `B`, …, and the adversary's
face `E`. Each face lists its questions, `Tag payload => Reply answer`. The state is a list of
fields, each given or drawn; a rule answers one question.

{{example ACLangTest/Lang/Protocol.lean#wire}}

A rule's body ends with `reply`, with its own question's answer. Rules for one question are tried
in order: `requires g` guards a rule, and a question whose answer carries data must have a last rule
with no guard, answering in every state (**S13**); a question with a bare answer that no rule
matches is answered with it. `rule r (i in {A, B}):` declares one rule per face. Comment lines that
open a resource's body are its **desiderata**: what a reader approves, shown first on its panel
(§10).

`resource N where …` generates:

| generated | is |
|---|---|
| `N.F.Tag` | the questions of face `F`, as an inductive |
| `N.F : CIface M` | face `F`: at each question, the types of its payload and its answer |
| `N.H`, `N.O` | the honest faces side by side; all faces, `E` last |
| `N.init`, `N.handler` | the state's preparation and the rules, as classical code |
| `N.res` | the resource, `CIface.Handler.res N.init N.handler` |
| `N` | the system of the core it is: `Converter ∅ (N.H.iface ⊕ᵢ N.E.iface)` |

**Classical faces.** A face whose questions and answers are classical is a classical interface:

{{decl ACLang.CIface}}

{{decl ACLang.CIface.iface}}

**Classical code.** A body is generated as a Lean function into `Eff`, the free monad on two
effects — draw uniformly, ask a question at a port — and compiled into the core once, by
`Eff.toProg`. That is what keeps proofs cheap: every fact about the compilation is proved once, by
induction on `Eff`, instead of in every proof by unfolding generated morphisms.

{{decl ACLang.Eff}}

{{decl ACLang.CIface.Handler}}

{{decl ACLang.CIface.Handler.res}}

{{decl ACLang.CIface.Handler.conv}}

A drawn field, `state face : Bool <-$ uniform Bool`, is drawn when the resource is prepared:

{{example ACLangTest/Lang/Resource.lean#coin}}

`resource N := M with …` is `M`'s declaration, its named rules replaced, on `M`'s faces — so an
assumption compares the two on one interface (`assumption a : e := M ~[e] N`):

{{example ACLangTest/Lang/Resource.lean#with}}

---

## §3 Bodies

| statement | does |
|---|---|
| `reply F.R e` | answers, and ends the body |
| `let p := e`, `x := e` | binds `p`; assigns the field `x` |
| `x <-$ uniform T`, `x <-$ d` | draws uniformly from `T`, or runs the randomised algorithm `d` |
| `x <- c.Q a`, `c.Q a` | asks the question `Q` inside (converters only) |
| `x <- alg a`, `x <- alg a using t` | runs an algorithm, its hash answered from the table `t` or by the component `t` |
| `when c : …`, `for x in xs : …` | `if`, `for` |
| `drop q` | discards quantum data (§7) |

Expressions are Lean terms, with a few words added so that they read as prose:

| words | mean |
|---|---|
| `xs push x`, `xs length`, `xs at i`, `xs index x`, `xs drop k` | list operations (`at` is `none` past the end) |
| `k in m`, `k not in m` | membership, in a list or a table: a condition (of `when`, `and`, `or`), else `(k in m)` |
| `x is none`, `is some`, `is empty`, `is nonempty` | conditions on options and lists |
| `a and b`, `a or b`, `not a` | conditions combined, `Bool` or decidable `Prop` alike |
| `x value`, `xs head`, `xs tail` | the payload a guard has established (**S9**) |
| `Map K V`, `empty` | a table, and the empty one |

**S9 holds by construction.** `x value`, `xs head`, `xs tail` and `m[k]` are read only below a
guard that establishes them — `when x is none: … reply …`, `when xs is empty: … reply …`, and the
lazy-sampling idioms `when x is none: x <-$ d` and `when k not in m: m[k] <-$ d` — and the body
below the guard is generated with the read substituted. A read no guard establishes is an error at
the specification.

**Schemes.** `scheme S where …` declares a primitive's types and algorithms, each a Lean function;
an algorithm that flips coins returns classical code that asks nothing, one that also asks a hash
returns code asking the one port of `CIface.oracle D R`. A handler runs it with its hash answered
from a table it keeps, or by a component below:

{{example ACLangTest/Lang/Scheme.lean#scheme}}

{{decl ACLang.Eff.lazy}}

{{decl ACLang.Eff.route}}

---

## §4 Protocols, blocking converters, systems

`protocol π where …` says what `π` assumes and builds, and gives one converter per party of what it
builds: from the faces at that party of what it assumes, to the party's face of what it builds — a
local protocol. A handler `on out.Q => …` answers a question at the outside; a call `x <- c.Q a`
asks one at the inside. Both name a question by any of the names on the way to it (`out.wire.Read`,
`reg.KeyPair`), the converter's own party settling what is left ambiguous.

{{example ACLangTest/Lang/Protocol.lean#relay}}

`π` is the parties' converters side by side, the assumed resources' ports regrouped by party:
`relay ρin ; (π.alice ‖ π.bob ‖ …) ; relay ρout`. Relays only move ports: every regrouping is laid
out twice — the parts of one nesting and of the other — and the relabelling between the two is
derived, its port equations proved by one tactic, `ports_rfl`.

**Blocking converters.** What stands in for a resource's adversary when nobody attacks is the
resource's business, and so it is declared, not built in: a converter from the resource's face `E`
to a benign outside `out`, or `skip` when nobody attacking means nobody asks anything. Every claim
that assumes or builds the resource uses it.

{{example ACLangTest/Lang/Protocol.lean#blocking}}

A resource with no adversarial face is blocked by `N.skip`, generated with it; a declared blocking
replaces it. A blocking converter needs what its resource needs of their common arguments — a
uniform draw, `Fintype` and `Nonempty` — and takes it as the resource does.

{{example ACLangTest/Lang/Protocol.lean#keyblock}}

**Systems.** `resource N := π on [ … ]` is the protocol run on what it assumes: a resource in its
own right, with the faces of what `π` builds and its components' adversarial faces. It is assumed,
compared and blocked like any resource.

{{example ACLangTest/Lang/Protocol.lean#system}}

---

## §5 Assumptions and claims

`assumption a : eps := X ~[eps] Y` defines `eps D` as the distance between `X` and `Y` seen by the
distinguisher `D`. `claim c : R -[ π, e ]-> T where …` defines `c.statement : Prop`, the core's
construction statement (`AC.Constructs`):

| part | is |
|---|---|
| the real world | the assumed resources, paired as the core pairs them (`AC.Converter.pair`) |
| the protocol | `π` |
| the ideal world | `T` |
| the simulator | declared in the `where` block, `simulator sim := …` (or `:= skip`), from `T`'s adversarial face to `R`'s |
| blocking | the components' blocking converters side by side, then an adapter to `T`'s benign outside; and `T`'s |
| errors | `0`, `(e)`, or `eps via ρ` — the assumption's error at the distinguisher with the reduction `ρ` absorbed |

{{example ACLangTest/Lang/Protocol.lean#claim}}

A reduction is declared in the `where` block too, from the game's faces to the claim's outside:

{{example ACLangTest/Lang/Protocol.lean#eps}}

A claim's error after `available within` is its availability error, the one against a benign
outside. A simulator may run resources of its own (`simulator sim uses [ … ] := …`).

**What the commands mean.** For each form there is a test stating the generated term and checking
it against the hand-written ac-core term it should be, `means a b rfl`:

{{example ACLangTest/Lang/Meaning.lean#meaning}}

---

## §6 Pipelines

A pipeline assembles a protocol from claims, and a claim over it is **proved by construction**: the
steps fold into one term of the core's composition theorems, and that term is the claim's proof.
`claim c : R -[ p ]-> T` defines `c.statement`, the composite protocol, the derived simulator and
the derived errors (each step's at an absorbed distinguisher), and `c.proof`, from the steps'
claims:

| pipeline | proof term |
|---|---|
| `s` | the hypothesis `s.statement` |
| `a ; b` | `seq`, `a` retargeted by `b`'s adapter (`ConstructsAgainst.retarget`) |
| `s on [x, …]` | `frame`: the rest of the bundle carried alongside |
| `a ‖ b` | `par` |
| `p with a := b` | `p`, its component `a` named `b` |
| `s ^ n` | `pow`: `n` copies side by side (plain claims) |

{{example ACLangTest/Lang/Pipeline.lean#pipelines}}

{{example ACLangTest/Lang/Pipeline.lean#power}}

**Joints (S10).** At `a ; b`, what `a` builds is what `b` assumes: the same resources, grouped
alike; names only address components. Composites put their blocking converters in shapes equal to,
but not the same as, the next joint's; `congr_block` restates them, and `sysq` proves the equation.

{{stmt ACLang.ConstructsAgainst.retarget}}

{{stmt AC.ConstructsAgainst.pow}}

---

## §7 Quantum data

A declaration may hold data the model cannot copy — an object of the model, in a field or as part of
a question or an answer. Its faces are then **hybrid**, and its bodies are programs of the core,
not classical code:

{{decl ACLang.QIface}}

Two kinds of data are kept apart. **Classical data is Lean**: the state's classical fields are read
on entry and written back at `reply`, a classical answer or measurement outcome is looked at as it
arrives (`caseAt`), and `let`, `when`, `for` are Lean's own. **Quantum data is in a context**, a list
of objects; the elaborator tracks which quantum values the program holds, in order, and writes
every rearrangement. A quantum value is used once: an operation consumes its inputs, a reply what it
answers with, nothing is discarded unless the specification says `drop`, and no classical
expression reads quantum data.

**Operations are Lean terms.** `x <- op a q` applies the morphism `op a` to the quantum values `q`
among the arguments, in order; it is a measurement exactly when the morphism lands in a register,
and a preparation when it takes no quantum value.

{{example ACLangTest/Lang/Quantum.lean#qbox}}

{{decl ACLang.ctx}}

{{decl ACLang.caseAt}}

---

## §8 Adaptive corruption

Corruption follows Hirt–Liu-Zhang–Maurer (TCC 2021, §3): corruption is an input at a **corruption
port** on a party's honest side, after which the party "makes accessible the entire local state" to
the adversary (passive) and, if active, the adversary "can in addition take over the inside and
outside interfaces". The core leaves this to the protocol (`AC.Converter.realWorld`); the language
writes it once, for every party.

**Parties.** A converter says how it is corrupted: `corrupted: passive`, `corrupted: active`, or a
block of its own — an adversary face `E` with handlers, and overrides of the party's own handlers
once it is corrupted.

{{example ACLangTest/Lang/Protocol.lean#corruptible}}

Every corruptible party is an instance of one **engine**: the party's answers, whether it is
corrupted, and a record of what it was asked and answered.

{{decl ACLang.engine}}

{{decl ACLang.CIface.Handler.corruptible}}

{{decl ACLang.CIface.Handler.custom}}

A protocol with corruptible parties is also generated **corruptible** (`π.corruptible`): each
party's engine, the corruption of a party passed on to the resources below it, with the proof that
it passes corruptions on and nothing else (`π.transparent`, from the classical code of its handlers):

{{stmt ACLang.CIface.Handler.conv_transparent}}

**Claims.** `claim c : … against adaptive Z where …` states `AC.AdvConstructs`: one construction per
honest set `X`, for the adversary structure `Z` closed downwards (`static Z` and `uc Z` are the
other models). Every resource is **watched** at the corruptible parties — what the protocol
assumes, in the real world, as what it builds, in the ideal world — so that one claim's ideal world
is the next one's assumption and claims compose as they are (HLM Lemma 3). At a party `p`, the
simulator for `X` sees what was asked there when `p` is outside `X` or corrupted, and once `p` is
actively corrupted it may ask `p`'s questions in `p`'s name.

{{example ACLangTest/Lang/Corrupt.lean#adaptive}}

{{decl ACLang.CIface.watched}}

Where the derived ideal world will not do, it is written out, `ideal for X := R`: `R`'s honest faces
are the target's, with `Corrupt => Corrupted` at each corruptible party, and its adversarial face is
the simulator's. A party corrupted in its own way requires it.

{{example ACLangTest/Lang/Corrupt.lean#written}}

{{example ACLangTest/Lang/Corrupt.lean#custom}}

**Active corruption, justified.** In call-return the distinguisher is environment and adversary at
once, and a resource cannot call it back. So an actively corrupted party's questions are answered
with `default`, and the distinguisher, which asked, already knows them. The **programmed reading**
lets the adversary choose those answers itself, after looking around the whole system; it is
equivalent to the default one followed by a converter `κ` on the party's ports:

{{stmt ACLang.engineP_equiv}}

The parties' `κ`s pull out of a protocol as one converter `π.takeover`, the same on both sides of a
claim, which passes corruptions on. So every adaptive claim comes with `c.programmed`: it holds in
the programmed reading as soon as it holds.

{{stmt ACLang.AdvConstructs.takeover}}

---

## §9 Proving things about a specification

**A claim is proved by a coupling.** `by_coupling κ up to ν [N, …] with x …` (ac-classical) proves a
perfectly secure claim, `c.statement`, from the declarations `N, …` it is about. It fuses each world
into one classical resource, applies the coupling theorem, and computes the coupling's equations from
the handlers' code, port by port. What is left is the claim's own mathematics, stated on the states'
registers `x …`. Here `κ` is a kernel from the ideal world's state to the real one's, and `ν`, if
given, a normaliser that makes an ideal state reachable. For the one-time pad (ac-otp `Lang.lean`)
the coupling is the hand proof's. Three equations are left: a key that unmasks, and twice a uniform
key that masks. The whole proof costs about the hand proof's heartbeats. A pipeline over the claim
then takes its proof verbatim: fusion is a technique of proofs, never in a statement.

**Fusion** (`fuse_q`, ac-helpers) takes a world the language built, a stack of classical converters
on classical resources, and returns it as one classical resource whose handler is the stack's code
substituted (`Eff.interp`). It works by a chain of lemmas proved once, model-generic (the register
β-law only, so a quantum model's classical part fuses too); no step of the world is ever computed.
A converter between classical faces, such as a simulator against blockers, fuses the same way.

**Couplings, and maps, in Lean.** Two classical resources are equivalent when a kernel between their
states commutes with their preparations and every step: an equation between the `PMF` computations
their code describes (`res_equiv_of_coupling`, up to a normaliser). Two classical converters are
equivalent when a map of states carries one's code to the other's (`conv_equiv_of_map`; `couple_map`
proves it). `couple κ up to ν [N, …]` proves two worlds equal. `split_port j` splits a generated
port into its tags, which `rintro ⟨⟩` does not.

**Generated definitions are sealed.** Once its command is done, every definition a command
generated is irreducible: a proof unfolds one only on purpose (`rw [N]`, `unfold N`), never by
accident down to morphisms, and a failed unification fails fast. What is a type stays as it is —
faces are reducible and a statement is a `Prop` — and so do a claim's real and ideal worlds, for
claims compose term for term. The tactics above need no unsealing: they unfold what they compute
with by its equations. To look inside a generated definition by hand, say so, `unseal N in`; to look
inside everything a declaration generated, `unseal_spec N in` — its panel lists what that is.

**The lemmas beneath** are classical reasoning in Lean. A classical converter is equivalent to a stack
of two when a map of states makes running the one and running the stack agree:

{{decl ACLang.Simulation}}

{{stmt ACLang.Simulation.equiv}}

Lemmas the language does not need for itself are in `ac-helpers`; what classical code means in a
given model is the model's package's business (`ac-classical`: in the classical model a handler's
step is the `PMF` computation its code describes).

**What proves what.** `by_coupling` is for a claim whose protocol has code of its own, against a plain
adversary, in the classical model. Everything else is composed from such claims, never fused:

| the claim | its proof |
|---|---|
| a protocol with code, classical | `by_coupling` (a stateful ideal blocker: `blocker f`) |
| a pipeline `c₁ ; c₂`, `c₁ ‖ c₂`, `c ^ n` | `c.proof h₁ h₂ …` from the proofs of its steps (a step's proof is taken verbatim) |
| an adaptive claim (corruption) | by hand: `by_coupling` refuses it by name |
| quantum components, a hand-written converter in a world | not covered by fusion; prove on the core |

**Keep a step narrow.** The cost of fusing a world grows with the nest of resources an `assumes` list
builds, not with the code: eight keys in one step cost about 87k heartbeats, the same eight split into
binary claims and composed by `‖` and `;` about 38k, one flat resource 7k. Prefer binary steps. The
measured techniques, by shape of statement, are in `ac-helpers/doc/proving.md`.

---

## §10 The editor

Every declaration gets a **panel** in Lean's infoview, attached to its source: put the cursor on it,
and the panel shows what the declaration amounts to — a resource's desiderata, ports and state; a
claim's arrow, status, errors and simulator — with the Lean the elaborator generated for it folded
beneath. `#generated c` prints that Lean; `set_option acspec.showPanels true` logs a panel's text,
for tests and for editors without the infoview.

{{example ACLangTest/Lang/Editor.lean#panel}}

**Statuses are read off the environment, never declared.** A claim is *proved by* `T` when `T` is a
theorem concluding its statement; `T`'s hypotheses are what it *needs*; `sorryAx` among its axioms
makes the status *sorry*. A pipeline claim with no proof of its own is *proved* once each of its
steps is. A panel sees what precedes it: a claim proved downstream of its specification is *open*
where it is declared.

**The printer.** A claim's derived parts are terms of the core; the panel prints them in the
language's notation:

| core | printed |
|---|---|
| `Converter.comp α β` | `α ; β` — `β` stacked on `α` |
| `Converter.comp α D`, `D` a distinguisher | `D ↩ α` — `α` absorbed into `D` |
| `Converter.par α β`, `parL α _`, `parR _ β` | `α ‖ β`, `α ‖ id`, `id ‖ β` |
| `Converter.pair X Y` | `[X, Y]` |
| `Converter.realWorld R π` | `R ; π` |
| `Converter.pow α n` | `α ^ n` |
| `Converter.relay ρ` | dropped where it is composed: a relay only moves ports |

A declaration applied to the parameters it is stated under is printed by its name alone.

**What a claim trusts: `#budget c`.** For a claim, and through a pipeline for each step it is made
of: each step's error (`exact` when it is `0`) and the assumptions it names; the total errors; each
step's proof, with what its theorem needs besides (its *side conditions*); and each assumption,
*discharged* — by a theorem tagged `@[discharges a]` — or not. An assumption's error is the exact
distance between its two resources, and nothing says it is small. A discharge says it in the core's
terms: `a`'s second resource is secure as its first's ideal, with nothing to build and nothing to
simulate, `AC.Secure 𝒟 X (Converter.id _) Y (Converter.id _) ε` — against every distinguisher, or
against a cost model's classes (§11); anything else is rejected. A step whose resources are its assumption's
pair *lifts* it: a fine thing for a claim to do, and not a proof of anything; the budget says so.
Claim panels show their budget folded.

{{example ACLangTest/Lang/Editor.lean#budget}}

**What a resource reveals: `#leakage R`.** A syntactic dataflow pass over the rules: per question,
the fields its answer reveals by value, those its rules' guards read — which an answer reveals by
which rule gave it — and the questions at other ports it **learns of**, through any chain of fields
written. A field written by a rule records that its question was asked, payload or not. It is a
reading aid, never a check: it over-approximates, and with quantum data it is weaker still, since
entanglement correlates what no dataflow sees. Resource panels show their leakage folded.

{{example ACLangTest/Lang/Editor.lean#leakage}}

**Navigation.** A declared name is the binder of what it generated, so Lean's symbol search
(Ctrl+T) and go-to-definition find resources, protocols, claims (their statements) and assumptions
(their errors); a pipeline's steps and the arguments of `#budget`, `#leakage`, `#strength` and
`#generated` point at them, with hover. Snippets for each declaration are in
`.vscode/acspec.code-snippets`; copy it into a project's `.vscode/` folder to use them there.

---

## §11 How strong a claim is

A claim's error is a function of the distinguisher, and a pipeline composes errors exactly: a sum of
each step's error at a distinguisher with what came before absorbed into it. To read a number off
it — `2^-n` for a key of length `n`, against adversaries asking `q` questions or running for `t`
steps — needs what the core deliberately leaves out: a **cost model**, what absorbing a converter
costs, and bounds on the assumptions within a budget.

**There is one notion of security, the core's**: an ε-2-cell against a class of distinguishers.
A cost model's distinguishers within a budget are such a class, and a claim's strength is the
claim against them — `c.strength`, an `AC.ConstructsAgainst`:

{{decl ACLang.CostModel}}

{{decl ACLang.CostModel.cls}}

{{decl ACLang.Overhead}}

{{stmt ACLang.constructs_within}}

The bounds `fa`, `fs` are read off the claim's errors term by term, by lemmas proved once about
`ErrBound`, a bound on an error within the budgets — arithmetic, never itself a security statement:

{{decl ACLang.ErrBound}}

{{stmt ACLang.errBound_absorb}}

{{stmt ACLang.errBound_powErrS}}

An assumption's bound is a discharge, stated in the core's terms and read through
`secure_id_iff`; an adaptive claim's strength is an `AC.AdvConstructsAgainst`
(`advConstructs_within`); a `uc` claim fixes its classes in the core, and has none.

{{stmt ACLang.secure_id_iff}}

**ac-lang owns this algebra and its display; a model package owns its cost models and its bounds.**
Time cannot be defined here: the morphisms a program is glued from are semantic and carry no cost.
Cost is a property of how a distinguisher is written, which a model package's program language
supplies. Two cost models are given. In the trivial one every distinguisher is within the one
budget, and bounds are uniform. **Queries** can be counted in every model, since a distinguisher is
a program and its questions are nodes of it:

{{decl AC.Prog.Asks}}

{{stmt ACLang.overhead_asks}}

Each classical converter the language generates is certified as it is generated — `N.asks`, how
many questions it asks per question it answers, read off its code and proved by it
(`acspec.certify`), and `N.askCode`, the same of its handler's code, which is what a model's own
cost model reads (ac-classical's VCVio queries) — and a protocol is read through its definition down
to its parties.

**`#strength c in M`** shows both bounds in `M` as functions of the budget `b` and the claim's
parameters; `at b := …, n := …` evaluates them, in bits — in floating point, for display. What
nothing provides — a bound on an assumption, what a converter costs — is *owed*: named in the bound
and listed beneath it, never a failure. **`strength c in M`** declares `c.strength`, with what is
owed as hypotheses, as an assumption is a hypothesis; the claim itself is one too, unless a proof
of it free of `sorry` is in scope. Without `in M`, `#strength c` uses every cost model a discharge
of the claim's assumptions is stated in, and claim panels show the same, folded.

{{example ACLangTest/Lang/Editor.lean#strength}}

{{example ACLangTest/Lang/Editor.lean#queries}}

**Bits under a conjecture.** A cost model that cannot measure time — none can, of a Lean function —
has no true bound below `1` on a computational assumption: a distinguisher computes a discrete
logarithm, at no cost. What is true is a reduction's bound, in terms of a *defined* quantity: the
best advantage of an explicit reduction within the budget. A number then needs an estimate of that
quantity — how well the best attack known does with those resources — and **`@[conjecture f] def est`**
declares one: `#strength … at` evaluates with `est` in place of `f`, and says so. An estimate is a
function, never a `Prop`: it enters no theorem, and `c.strength` keeps `f`. `at` also fixes a
constant (`Fintype.card := 2 ^ 256`), every application of it.

{{example ACLangTest/Lang/Conjecture.lean#conjecture}}

**A guard keeps it so.** Every security statement the language declares — a claim's statement, a
pipeline's proof, an adaptive claim's programmed reading, `c.strength` — is checked, as it is
declared, to conclude one of the core's statements (`checkSecurity`); anything else is an internal
error.

---

## §12 Every static check

| check | where | says |
|---|---|---|
| **S9** | bodies | a payload (`x value`, `xs head`, `xs tail`, `m[k]`) is read only below a guard that establishes it |
| **S10** | pipelines | at a joint, what one claim builds is what the next assumes, grouped alike; `on` names the bundle's first part; a party is corruptible alike on both sides |
| **S13** | resources | a question whose answer carries data is answered in every state |
| replies | rules, handlers | a body ends with `reply`, with its own question's answer |
| handlers | converters | each outside question is answered by exactly one handler (or `skip`) |
| quantum data | bodies | used once, never copied, never read by a classical expression, discarded only by `drop` |
| models | every declaration | each type held is one the model can hold (`CanHold`) |
| corruption | adaptive claims | a party holding quantum data cannot be corrupted (its record would copy it); a custom party needs `ideal for X` |
