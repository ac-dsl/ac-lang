/-
# The commands

Every command of the language, bound to its elaborator. There is one elaborator per command: the
language has one meaning, in whatever model the file names with `model M`. Here the classical core
meets its extensions: a protocol with corruptible parties is also generated corruptible, a claim
`against` an adversary is an adaptive claim, and a pipeline composes adaptive claims as
`ACLang.Adaptive` does.
-/
import ACLang.Elab.Scheme
import ACLang.Elab.System
import ACLang.Adaptive.Elab.Claim
import ACLang.Adaptive.Elab.Pipeline

namespace AcSpec

open Lean Elab Command ACLang.Elab

/-- **`model M`**: the model the file's specifications are written in — a model such as the
classical or the quantum one, or a variable, for a specification written for every model. -/
scoped syntax (name := acModel) "model " ident : command

macro_rules
  | `(model $m:ident) => `(set_option acspec.model $(Syntax.mkStrLit m.getId.toString))

@[command_elab acResource] def elabResourceCmd : CommandElab := elabResource
@[command_elab acResourceWith] def elabResourceWithCmd : CommandElab := elabResourceWith
@[command_elab acScheme] def elabSchemeCmd : CommandElab := elabScheme
@[command_elab acSchemeUse] def elabSchemeUseCmd : CommandElab := elabSchemeUse
@[command_elab acSystem] def elabSystemCmd : CommandElab := elabSystem
@[command_elab acProtocol] def elabProtocolCmd : CommandElab := fun stx => do
  genCorruptible (← elabProtocol stx)
@[command_elab acBlocking] def elabBlockingCmd : CommandElab := (elabBlocking · false)
@[command_elab acBlockingSkip] def elabBlockingSkipCmd : CommandElab := (elabBlocking · true)
@[command_elab acAssumption] def elabAssumptionCmd : CommandElab := elabAssumption
@[command_elab acClaim] def elabClaimCmd : CommandElab := fun stx => do
  if stx[10]!.getNumArgs > 0 then
    let tComp := stx[9]!
    elabAdvClaim stx (← readRes stx[3]!) (.leaf tComp[0]!.getId tComp[2]!) tComp
  else elabClaim stx
@[command_elab acProtocolPipe] def elabProtocolPipeCmd : CommandElab := elabProtocolPipe
@[command_elab acClaimPipe] def elabClaimPipeCmd : CommandElab := elabClaimPipe advSteps

end AcSpec
