/-
# The commands

Every command of the language, bound to its elaborator. There is one elaborator per command: the
language has one meaning, in whatever model the file names with `model M`.
-/
import ACLang.Lower.Pipeline
import ACLang.Lower.Scheme
import ACLang.Lower.System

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
@[command_elab acProtocol] def elabProtocolCmd : CommandElab := elabProtocol
@[command_elab acBlocking] def elabBlockingCmd : CommandElab := (elabBlocking · false)
@[command_elab acBlockingSkip] def elabBlockingSkipCmd : CommandElab := (elabBlocking · true)
@[command_elab acAssumption] def elabAssumptionCmd : CommandElab := elabAssumption
@[command_elab acClaim] def elabClaimCmd : CommandElab := elabClaim
@[command_elab acProtocolPipe] def elabProtocolPipeCmd : CommandElab := elabProtocolPipe
@[command_elab acClaimPipe] def elabClaimPipeCmd : CommandElab := elabClaimPipe

end AcSpec
