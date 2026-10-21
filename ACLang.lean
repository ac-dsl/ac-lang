/-
# ac-lang — the language of the AC DSL

What a user writes, and the statements it elaborates to. It depends on `ac-core` only, and names no
model: a specification is written once and means something in every model (classical, quantum) that
has the instances it uses.

## What generated code is made of (`ACLang.Target`)

| Module | Contents |
|---|---|
| `ACLang.Target.Context` | contexts of quantum data; the program combinators; their run and `if` equations |
| `ACLang.Target.Registers` | a state's classical registers as one tuple; classically controlled maps |
| `ACLang.Target.Sample` | uniform sampling, as a class per type, with the laws a coupling uses |
| `ACLang.Target.Classical` | which Lean types a model can hold (`Classical`, `CanHold`): the model's own registers and draws |
| `ACLang.Target.Hybrid` | faces that carry quantum data (`QIface`): classical parts in a register, quantum parts beside it |
| `ACLang.Target.Eff` | classical code as Lean data (a free monad), compiled once into the core; classical handlers |
| `ACLang.Target.Scheme` | a scheme's algorithms: their hash answered from a table (`Eff.lazy`) or by a component (`Eff.route`) |
| `ACLang.Target.Pow` | `n` copies side by side: of interfaces, converters, systems; a construction, `n` times (`ConstructsAgainst.pow`) |
| `ACLang.Target.Compose` | retargeting availability along an adapter: what joins two claims in a pipeline |
| `ACLang.Target.Corrupt` | corruptible parties after HLM §3: the corruption port, passive leaks, active takeover; the ideal world at a party |
| `ACLang.Target.Simulate` | a classical converter is equivalent to a stack, from an equation between Lean code (`Handler.equiv_comp`) |
| `ACLang.Target.Regroup` | converters side by side, each on part of its ports: pulled out of the regrouping (`Unzips.slide`) |
| `ACLang.Target.Takeover` | active corruption, justified: answering with `default` is equivalent to letting the adversary program the answers |
-/
import ACLang.Target.Context
import ACLang.Target.Registers
import ACLang.Target.Sample
import ACLang.Target.Classical
import ACLang.Target.Hybrid
import ACLang.Target.Eff
import ACLang.Target.Scheme
import ACLang.Target.Pow
import ACLang.Target.Compose
import ACLang.Target.Corrupt
import ACLang.Target.Simulate
import ACLang.Target.Regroup
import ACLang.Target.Takeover
import ACLang.Syntax
import ACLang.Read
import ACLang.Lower.Stmt
import ACLang.Lower.QStmt
import ACLang.Lower.Resource
import ACLang.Lower.Scheme
import ACLang.Lower.Converter
import ACLang.Lower.Claim
import ACLang.Lower.Pipeline
import ACLang.Lower.System
import ACLang.Commands
