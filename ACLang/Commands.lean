/-
# The commands

Every command of the language, bound to its elaborator. There is one elaborator per command: the
language has one meaning, in whatever model the file names with `model M`. Here the classical core
meets its extensions: a protocol with corruptible parties is also generated corruptible, a claim
`against` an adversary is an adaptive claim, and a pipeline composes adaptive claims as
`ACLang.Adaptive` does.

**Generated definitions are irreducible**, once their command is done: a proof about a specification
unfolds one of them only on purpose (`rw [N]`, `unfold N`), never by accident down to morphisms. What
is a type stays as it is: faces are reducible, and a statement is a `Prop`.
-/
import ACLang.Elab.Scheme
import ACLang.Elab.System
import ACLang.Adaptive.Elab.Claim
import ACLang.Adaptive.Elab.Pipeline

namespace AcSpec

open Lean Elab Command Meta ACLang.Elab

/-- Run a command, then make the definitions it generated irreducible. -/
def sealed (k : CommandElab) : CommandElab := fun stx => do
  let before := (← getEnv).constants.map₂
  k stx
  let env ← getEnv
  let ns ← liftTermElabM <| env.constants.map₂.foldl (init := pure #[]) fun acc n c => do
    let .defnInfo d := c | acc
    if before.contains n || isMatcherCore env n || isInstanceCore env n ||
        getReducibilityStatusCore env n != .semireducible then acc
    else if ← forallTelescope d.type fun _ b => pure b.isSort then acc
    else return (← acc).push (mkIdent (`_root_ ++ n))
  unless ns.isEmpty do elabCommand (← `(attribute [irreducible] $ns*))

/-- **`model M`**: the model the file's specifications are written in — a model such as the
classical or the quantum one, or a variable, for a specification written for every model. -/
scoped syntax (name := acModel) "model " ident : command

macro_rules
  | `(model $m:ident) => `(set_option acspec.model $(Syntax.mkStrLit m.getId.toString))

@[command_elab acResource] def elabResourceCmd : CommandElab := sealed elabResource
@[command_elab acResourceWith] def elabResourceWithCmd : CommandElab := sealed elabResourceWith
@[command_elab acScheme] def elabSchemeCmd : CommandElab := elabScheme
@[command_elab acSchemeUse] def elabSchemeUseCmd : CommandElab := elabSchemeUse
@[command_elab acSystem] def elabSystemCmd : CommandElab := sealed elabSystem
@[command_elab acProtocol] def elabProtocolCmd : CommandElab := sealed fun stx => do
  genCorruptible (← elabProtocol stx)
@[command_elab acBlocking] def elabBlockingCmd : CommandElab := sealed (elabBlocking · false)
@[command_elab acBlockingSkip] def elabBlockingSkipCmd : CommandElab := sealed (elabBlocking · true)
@[command_elab acAssumption] def elabAssumptionCmd : CommandElab := sealed elabAssumption
@[command_elab acClaim] def elabClaimCmd : CommandElab := sealed fun stx => do
  if stx[10]!.getNumArgs > 0 then
    let tComp := stx[9]!
    elabAdvClaim stx (← readRes stx[3]!) (.leaf tComp[0]!.getId tComp[2]!) tComp
  else elabClaim stx
@[command_elab acProtocolPipe] def elabProtocolPipeCmd : CommandElab := sealed elabProtocolPipe
@[command_elab acClaimPipe] def elabClaimPipeCmd : CommandElab := sealed (elabClaimPipe advSteps)

end AcSpec
