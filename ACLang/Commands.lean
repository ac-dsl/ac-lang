/-
# The commands

Every command of the language, bound to its elaborator. There is one elaborator per command: the
language has one meaning, in whatever model the file names with `model M`. Here the classical core
meets its extensions: a protocol with corruptible parties is also generated corruptible, a claim
`against` an adversary is an adaptive claim, and a pipeline composes adaptive claims as
`ACLang.Adaptive` does.

**Generated definitions are irreducible**, once their command is done: a proof about a specification
unfolds one of them only on purpose (`rw [N]`, `unfold N`, or `unseal_spec N in` for all that `N`
generated, listed on its panel), never by accident down to morphisms. What is a type stays as it
is: faces are reducible, and a statement is a `Prop`.

**Every security statement it generates is the core's**: a claim's statement, a pipeline's proof
and an adaptive claim's programmed reading are checked to conclude one of ac-core's statements
(`checkSecurity`), as `c.strength` is. **What each generated classical converter asks is
certified** (`ACLang.Editor.Strength`), for the queries cost model, before it is sealed.

**Every declaration gets its panel** (`ACLang.Editor.Panel`), once it is elaborated and sealed: with
a resource's leakage and a claim's budget and strength folded beneath.
-/
import ACLang.Elab.Scheme
import ACLang.Elab.System
import ACLang.Adaptive.Elab.Claim
import ACLang.Adaptive.Elab.Pipeline
import ACLang.Editor.Panel
import ACLang.Editor.Leakage
import ACLang.Editor.Budget
import ACLang.Editor.Strength

namespace AcSpec

open Lean Elab Command Meta ACLang.Elab

/-- Does the generated `n` state security: a claim's statement, a pipeline's proof, an adaptive
claim's programmed reading? -/
def statesSecurity : Name → ConstantInfo → Bool
  | .str _ "statement", .defnInfo _ | .str _ "proof", .thmInfo _ | .str _ "programmed", .thmInfo _ => true
  | _, _ => false

/-- Run a command, check that every security statement it generated is the core's
(`checkSecurity`), certify what the classical converters it generated ask (`certifyAsks`), then
make the definitions it generated irreducible. -/
def sealed (k : CommandElab) : Syntax → CommandElabM (Array Name) := fun stx => do
  let before := (← getEnv).constants.map₂
  k stx
  let env ← getEnv
  let news := env.constants.map₂.foldl (init := #[]) fun acc n c =>
    if before.contains n || !(c matches .defnInfo _) then acc else acc.push n
  let secured := env.constants.map₂.foldl (init := #[]) fun acc n c =>
    if !before.contains n && statesSecurity n c then acc.push n else acc
  secured.forM fun n => liftTermElabM (checkSecurity n)
  news.forM fun n => liftTermElabM (certifyAsks n)
  let ns ← liftTermElabM <| news.foldlM (init := #[]) fun acc n => do
    let some (.defnInfo d) := env.find? n | return acc
    if isMatcherCore env n || isInstanceCore env n ||
        getReducibilityStatusCore env n != .semireducible then return acc
    else if ← forallTelescope d.type fun _ b => pure b.isSort then return acc
    else return acc.push n
  unless ns.isEmpty do
    elabCommand (← `(attribute [irreducible] $(ns.map fun n => mkIdent (`_root_ ++ n))*))
  return ns

/-- **`model M`**: the model the file's specifications are written in — a model such as the
classical or the quantum one, or a variable, for a specification written for every model. -/
scoped syntax (name := acModel) "model " ident : command

macro_rules
  | `(model $m:ident) => `(set_option acspec.model $(Syntax.mkStrLit m.getId.toString))

/-- The declared name, as a binder of what it generated — a claim's statement, or the constant
itself — so that Lean's symbol search and go-to-definition find it. An assumption declares its
error. -/
def declares (stx : Syntax) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let id := if stx.isOfKind ``AcSpec.acAssumption then stx[3]! else stx[1]!
  let some c := [ns ++ id.getId ++ `statement, ns ++ id.getId].find? (← getEnv).contains | return
  liftTermElabM do Term.addTermInfo' id (← mkConstWithLevelParams c) (isBinder := true) |> discard

/-- Elaborate a declaration, seal what it generated — recorded, for `unseal_spec` — and attach its
panel, which lists what was sealed. -/
def declaration (k : CommandElab) (report : Syntax → CommandElabM Report) : CommandElab := fun stx => do
  let ns ← sealed k stx
  modifyEnv (sealedExt.addEntry · ((← getCurrNamespace) ++ stx[1]!.getId, ns))
  declares stx
  let r ← report stx
  let rel ← ns.mapM fun n => relText (toString n)
  attachPanel stx (if ns.isEmpty then r else
    { r with folds := r.folds.push ("sealed (unseal_spec)", " ".intercalate rel.toList) })

/-- A resource's report, with its leakage report folded beneath. -/
def resourcePanel (stx : Syntax) : CommandElabM Report := do
  let r ← resourceReport stx
  let some ls ← leakageOf r.decl | return r
  return { r with folds := #[("leakage", "\n".intercalate ls.toList)] }

-- what converters cost: nothing in the trivial cost model; in queries, what they ask
attribute [overhead] ACLang.overhead_trivial ACLang.overhead_asks AC.Converter.asksPer_id
  AC.Converter.asksPer_relay AC.Converter.asksPer_comp AC.Converter.asksPer_parL
  AC.Converter.asksPer_parR AC.Converter.asksPer_par AC.Converter.asksPer_act
  AC.Converter.asksPer_absorbR AC.Converter.asksPer_absorbL AC.Converter.asksPer_world

/-- A claim's report, with its budget folded beneath, and its strength in the cost models its
assumptions are bounded in. -/
def claimPanel (stx : Syntax) : CommandElabM Report := do
  let r ← claimReport stx
  let ls ← liftTermElabM <| budget r.decl
  let st ← liftTermElabM do
    if (← modelsOf r.decl).isEmpty then return #[] else (← strengthLines r.decl none).mapM relText
  let st := if st.isEmpty then #[] else #[("strength", "\n".intercalate st.toList)]
  return { r with folds := #[("budget", "\n".intercalate ls.toList)] ++ st }

/-- Elaborate `resource N … where …`. -/
@[command_elab acResource] def elabResourceCmd : CommandElab :=
  declaration (fun stx => do elabResource stx; autoBlocking stx) resourcePanel
/-- Elaborate `resource N := M with …`. -/
@[command_elab acResourceWith] def elabResourceWithCmd : CommandElab :=
  declaration elabResourceWith resourcePanel
/-- Run the elaborator of the command `kind` on a documented command's remaining arguments, then attach the
docstring to the declaration it names. -/
def documented (kind : SyntaxNodeKind) (run : CommandElab) : CommandElab := fun stx => do
  run (.node stx.getHeadInfo kind stx.getArgs[1:].toArray)
  let n := (← getCurrNamespace) ++ stx[2].getId
  liftTermElabM <| addDocString n mkNullNode (TSyntax.mk stx[0])
/-- Elaborate `/-- … -/ resource N … where …`. -/
@[command_elab docResource] def elabDocResource : CommandElab := documented ``acResource elabResourceCmd
/-- Elaborate `/-- … -/ resource N := M with …`. -/
@[command_elab docResourceWith] def elabDocResourceWith : CommandElab :=
  documented ``acResourceWith elabResourceWithCmd
/-- Elaborate `scheme S where …`. -/
@[command_elab acScheme] def elabSchemeCmd : CommandElab := declaration elabScheme (plainReport "scheme" [])
/-- Elaborate `scheme S`, bringing a declared scheme into scope. -/
@[command_elab acSchemeUse] def elabSchemeUseCmd : CommandElab := elabSchemeUse
/-- Elaborate `resource N := π on [ … ]`. -/
@[command_elab acSystem] def elabSystemCmd : CommandElab :=
  declaration elabSystem (plainReport "resource" ["resource"])
/-- Elaborate `/-- … -/ resource N := π on [ … ]`. -/
@[command_elab docSystem] def elabDocSystem : CommandElab := documented ``acSystem elabSystemCmd
/-- Elaborate `protocol π where …`. -/
@[command_elab acProtocol] def elabProtocolCmd : CommandElab :=
  declaration (fun stx => do genCorruptible (← elabProtocol stx))
    (plainReport "protocol" ["assumes", "builds", "converter", "corrupted"])
/-- Elaborate `blocking b for E of R := …`. -/
@[command_elab acBlocking] def elabBlockingCmd : CommandElab :=
  declaration (elabBlocking · false) (plainReport "blocking" ["blocking", "interface", "state"])
/-- Elaborate `blocking b for E of R := skip`. -/
@[command_elab acBlockingSkip] def elabBlockingSkipCmd : CommandElab :=
  declaration (elabBlocking · true) (plainReport "blocking" ["blocking"])
/-- Elaborate `assumption a : eps := X ~[eps] Y`. -/
@[command_elab acAssumption] def elabAssumptionCmd : CommandElab :=
  declaration elabAssumption (plainReport "assumption" ["assumption"])
/-- Elaborate `claim c : R -[ π, e ]-> T where …`. -/
@[command_elab acClaim] def elabClaimCmd : CommandElab := declaration (fun stx => do
  if stx[10]!.getNumArgs > 0 then
    let tComp := stx[9]!
    elabAdvClaim stx (← readRes stx[3]!) (.leaf tComp[0]!.getId tComp[2]!) tComp
  else elabClaim stx) claimPanel
/-- Elaborate `protocol p := pipeline`. -/
@[command_elab acProtocolPipe] def elabProtocolPipeCmd : CommandElab :=
  declaration elabProtocolPipe (plainReport "protocol" ["protocol"])
/-- Elaborate `claim c : R -[ p ]-> T` over a pipeline. -/
@[command_elab acClaimPipe] def elabClaimPipeCmd : CommandElab :=
  declaration (elabClaimPipe advSteps) claimPanel

end AcSpec
