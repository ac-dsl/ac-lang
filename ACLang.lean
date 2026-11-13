/-
# ac-lang — the language of the AC DSL

What a user writes, and the statements it elaborates to. It depends on `ac-core` only, and names no
model: a specification is written once and means something in every model (classical, quantum) that
has the instances it uses.

The code is in three parts. The **classical core** (`Target`, `Elab`) is the language. **`Quantum`**
extends it to data that cannot be copied, **`Adaptive`** to adaptive corruption; neither the core
nor one extension imports the other extension, and `Commands` wires them together.

## The classical core

What generated code is made of (`ACLang.Target`):

| Module | Contents |
|---|---|
| `ACLang.Target.Context.{Defs,Basic}` | contexts of quantum data; the program combinators / the equations that run them |
| `ACLang.Target.Code` | quantum code as Lean data (`QCode`, indexed by the quantum values held), compiled once into the core (`QCode.toProg`); the closing morphism of a body (`finish`) |
| `ACLang.Target.Registers` | a state's classical registers, read and written as one tuple |
| `ACLang.Target.Footprint` | a handler acting on the fields it uses alone (`actH`): quantum fields picked (`act`), classical fields looked at from the end of the state (`lookAt`) |
| `ACLang.Target.Sample` | uniform sampling, as a class per type, with the laws a coupling uses |
| `ACLang.Target.Classical` | which Lean types a model can hold (`Classical`, `CanHold`): the model's own registers and draws |
| `ACLang.Target.Eff.{Defs,Basic}` | classical code as Lean data (a free monad), compiled once into the core; classical handlers / what compiled code does |
| `ACLang.Target.Scheme` | a scheme's algorithms: their hash answered from a table (`Eff.lazy`) or by a component (`Eff.route`) |
| `ACLang.Target.Pow.{Defs,Basic}` | `n` copies side by side: of interfaces, converters, systems; a construction, `n` times (`ConstructsAgainst.pow`) |
| `ACLang.Target.Ports` | `ports_rfl`: a relay's port equations, port by port |
| `ACLang.Target.Compose` | retargeting availability along an adapter: what joins two claims in a pipeline |
| `ACLang.Target.Simulate.{Defs,Basic}` | a classical converter is equivalent to a stack, from an equation between Lean code (`Simulation.equiv`) |
| `ACLang.Target.Cost.{Defs,Basic}` | the hook for concrete security: cost models, overheads, strengths; how bounds compose |
| `ACLang.Target.Cost.Queries` | counting queries, in every model: the `queries` cost model, what converters ask |

The elaborators (`ACLang.Elab`): `Emit` (helpers), `Stmt` (classical bodies), `View` (faces as a
converter sees them), `Decl` (what every generator shares), `Resource`, `Converter`, `Dispatch` (classical or quantum), `Protocol`,
`Claim`, `Pipeline`, `Scheme`, `System`.

## Quantum data

| Module | Contents |
|---|---|
| `ACLang.Quantum.Hybrid` | faces that carry quantum data (`QIface`): classical parts in a register, quantum parts beside it |
| `ACLang.Quantum.Elab.Stmt` | bodies holding quantum data, as `QCode` |
| `ACLang.Quantum.Elab.Decl` | resources and converters that hold quantum data |

## Adaptive corruption

| Module | Contents |
|---|---|
| `ACLang.Adaptive.Transparent` | classical converters that pass corruptions on |
| `ACLang.Adaptive.Corrupt.{Defs,Basic}` | one engine for corruptible parties after HLM §3 (passive, active, custom) and the ideal world at a party / it passes corruptions on |
| `ACLang.Adaptive.Regroup.{Defs,Basic}` | converters side by side, each on part of its ports: pulled out of the regrouping (`Unzips.slide`) |
| `ACLang.Adaptive.Takeover.{Defs,Basic}` | active corruption, justified: answering with `default` is equivalent to letting the adversary program the answers |
| `ACLang.Adaptive.Compose` | adversary structures closed downwards; changing an adaptive claim's blocking up to `≈` |
| `ACLang.Adaptive.Elab.Protocol` | the corruptible protocol, its labels and transparency; `π.takeover` |
| `ACLang.Adaptive.Elab.Claim` | claims against adaptive, static and UC corruption; watched resources; `ideal for X` |
| `ACLang.Adaptive.Elab.Pipeline` | composing adaptive claims |

## The editor

| Module | Contents |
|---|---|
| `ACLang.Editor.Print` | the core's terms printed in the language's notation: `D ↩ α`, `α ; β`, `α ‖ β`, `[X, Y]` |
| `ACLang.Editor.Panel` | each declaration's panel in the infoview, claims' statuses read off the environment, `#generated` |
| `ACLang.Editor.Leakage` | `#leakage R`: what each answer reveals, and of what — a dataflow pass, a reading aid |
| `ACLang.Editor.Budget` | `#budget c`, `@[discharges a]`: what a claim trusts, and how much of it is proved |
| `ACLang.Editor.Strength` | `#strength c in M`, `strength c in M`, `@[overhead]`: the bound a claim composes to, in a cost model; certificates of what converters ask |
-/
import ACLang.Target.Context.Basic
import ACLang.Target.Registers
import ACLang.Target.Sample
import ACLang.Target.Classical
import ACLang.Target.Eff.Basic
import ACLang.Target.Ports
import ACLang.Target.Scheme
import ACLang.Target.Pow.Basic
import ACLang.Target.Compose
import ACLang.Target.Simulate.Basic
import ACLang.Target.Cost.Basic
import ACLang.Target.Cost.Queries
import ACLang.Quantum.Hybrid
import ACLang.Adaptive.Transparent
import ACLang.Adaptive.Corrupt.Basic
import ACLang.Adaptive.Regroup.Basic
import ACLang.Adaptive.Takeover.Basic
import ACLang.Adaptive.Compose
import ACLang.Commands
