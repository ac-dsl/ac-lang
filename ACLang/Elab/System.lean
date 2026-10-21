/-
# Systems

`resource N := π on [ … ]` is the protocol `π` run on the resources it assumes, their adversarial
faces passed through: the real world of a construction, as a resource in its own right. It may be
assumed, built, compared in an assumption and run on, like any resource.

| generated | is |
|---|---|
| `N.F` | face `F` of what `π` builds |
| `N.H`, `N.E` | what `π` builds, its honest faces; the components' adversarial faces, side by side |
| `N` | `R ; (π ‖ id) : Converter ∅ (N.H.iface ⊕ᵢ N.E.iface)`, for `R` the components paired |

Its ports are those of what `π` builds (`Face.owner`). A system takes the variables in scope, not
arguments.
-/
import ACLang.Elab.Claim
import ACLang.Elab.Protocol

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- **Elaborate `resource N := π on [ … ]`.** -/
def elabSystem (stx : Syntax) : CommandElabM Unit := do
  let N := stx[1]!.getId
  let ns ← getCurrNamespace
  let M ← model
  let πC ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[3]!
  let some info := (protocolExt.getState (← getEnv)).find? πC
    | throwErrorAt stx[3]! "`{πC}` is not a protocol declared in this language"
  -- S10: the system runs `π` on what `π` assumes, as `π` lists it
  let R ← readRes stx[5]!
  let comps := R.leaves
  let flat := match R with | .group ps => ps.all (· matches .leaf ..) | .leaf .. => true | .pow .. => false
  unless flat && comps.size == info.comps.size && (comps.zip info.comps).all fun ((n, t), (n', t')) =>
      (n == n' || n == `_) && synEq t t' do
    throwErrorAt stx[5]! "S10: `{πC}` runs on [{", ".intercalate (info.comps.toList.map fun (n, t) =>
      s!"{n} : {t.prettyPrint}")}]"
  let (tc, tIt, _, tArgs) ← resRef info.target
  for f in tIt.honest do
    emit (← `(command| @[reducible] noncomputable def $(mkIdent (N ++ f.name)) : ACLang.CIface $M :=
      $(← refTo (tc ++ f.name) tArgs)))
  emit (← `(command| @[reducible] noncomputable def $(mkIdent (N ++ `H)) : ACLang.CIface $M :=
    $(← refTo (tc ++ `H) tArgs)))
  let eve : View := .sum (← info.comps.mapM fun (n, t) => return (n, ← faceOfRef t .eve))
  emit (← `(command| @[reducible] noncomputable def $(mkIdent (N ++ `E)) : ACLang.CIface $M :=
    $(← eve.iface)))
  let (NH, NE) := (← refTo (ns ++ N ++ `H), ← refTo (ns ++ N ++ `E))
  let ER ← R.iface `E
  let x ← fresh
  let pats := #[← `(Sum.inl $x)] ++ (← (← R.pats x).mapM fun p => `(Sum.inr $p))
  let out ← relabelId (← `(($(← refTo (tc ++ `H) tArgs)).iface ⊕ᵢ $ER)) (← `(($NH).iface ⊕ᵢ ($NE).iface))
    pats
  emit (← `(command|
    /-- The system: the protocol, run on the resources it assumes. -/
    noncomputable def $(mkIdent N) :
        AC.Converter (C := $M) AC.Interface.empty (($NH).iface ⊕ᵢ ($NE).iface) :=
      AC.Converter.comp $(← R.world)
        (AC.Converter.comp (AC.Converter.parL $(← refTo πC) $ER) (AC.Converter.relay $out))))
  modifyEnv (systemExt.addEntry · (ns ++ N, info.target, info.comps))

end ACLang.Elab
