/-
# What the commands mean

For one instance of each command form, the term it elaborates to, checked against the ac-core term
it should be: `means a b rfl` says `a` is `b` by definition, the generated definition unsealed. A
hole in `b` is a part the test does not pin down — a relay, which only moves ports, or a blocking
converter or simulator the declaration writes itself.
-/
import ACLangTest.Lang.Corrupt
import ACLangTest.Lang.Pipeline
import ACLangTest.Lang.Resource

open ACLang ACLangTest.Resource

noncomputable section

namespace ACLangTest.Protocol

/-- `a` is `b`, by definition. -/
theorem means {α : Sort _} (a b : α) (_ : a = b) : True := trivial

variable (M : Type) (n : ℕ)

unseal COIN in
/-- A resource is its handler run from its preparation, its faces side by side as the core's sum;
`resource N := M with …` is `M`, a rule replaced. -/
example : True := means COIN (COIN.res.toConv.comp (AC.Converter.relay (CIface.sumRelabel COIN.H COIN.E))) rfl
unseal COIN.res in example : True := means COIN.res (CIface.Handler.res COIN.init COIN.handler) rfl
unseal SILENT.res WIRE.res in example : True := means (SILENT.res Nat).State (WIRE.res Nat).State rfl

-- #region meaning
unseal relay.alice in
/-- A party is its handler run from its preparation; a protocol, its parties side by side between
relays. -/
example : True := means (relay.alice M) (CIface.Handler.conv relay.alice.init (relay.alice.handler M)) rfl
unseal relay in example : True := means (relay M) ((AC.Converter.relay _).comp
  (((relay.alice M).par (relay.bob M)).comp (AC.Converter.relay _))) rfl

unseal RELAYED in
-- #endregion
/-- A system is its protocol run on what it assumes, the adversary's ports passed through. -/
example : True := means (RELAYED M)
  ((WIRE M).comp (((relay M).parL (WIRE.E M).iface).comp (AC.Converter.relay _))) rfl

unseal eps in
/-- An assumption is the distance between its two resources. -/
example (D : AC.Distinguisher ((BOX.H M).iface ⊕ᵢ (BOX.E M).iface)) : True := means (eps M D) (AC.dist D (BOX M) (BOX M)) rfl

/-- A claim states a construction: from what it assumes, the protocol constructs what it builds,
nobody attacking blocked by the blocking converters, the simulator behind a relay. -/
example : True := means (relay_secure.statement M) (AC.Constructs (WIRE M) (relay M) (BOX M)
  ((flush M).comp (relay_secure.zeta M)) (idle M) ((relay_secure.sim M).comp (AC.Converter.relay _))
  (fun _ => 0) (fun _ => 0)) rfl

/-- An error through a reduction is the assumption's error, the reduction absorbed. -/
example : True := means (relay_eps.statement M) (AC.Constructs (WIRE M) (relay M) (BOX M)
  ((flush M).comp (relay_eps.zeta M)) (idle M) _ (fun _ => 0) (fun D => eps M (AC.Converter.comp _ D))) rfl

/-- A claim against adaptive corruption: for each honest set, the corruptible protocol on the
resources watched against the target watched, under the adversary structure closed downwards. -/
example : True := means (relayC_adaptive.statement M)
  (AC.AdvConstructs (AC.AdvModel.Adaptive (relayC.label M) (downClosure {∅, {"A"}, {"B"}}))
    (relayC.label M) (fun X => relayC_adaptive.real M X) (fun X => relayC_adaptive.ideal M X)
    (fun _ => _) (fun _ => _) _ (fun _ _ => 0) (fun _ _ => 0)) rfl
example (X : Set String) : True := means (relayC_adaptive.real M X) (AC.Converter.realWorld _ (relayC.corruptible M)) rfl
example (X : Set String) : True := means (relayC_adaptive.ideal M X) (AC.Converter.realWorld (BOX M) _) rfl

/-- `ideal for X := R`: the ideal world is `R`, its ports relayed to the target's and the corruption
ports. -/
example (X : Set String) : True := means (relayC_written.ideal M X) ((IDEALBOX X M).comp (AC.Converter.relay _)) rfl

/-- `;`: the protocols stacked, from the first's assumption to the second's target. -/
example : True := means (twice_secure.statement M)
  (AC.ConstructsAgainst Set.univ Set.univ (WIRE M) ((relay M).comp (pass M)) (BOX M) _ _ _ _ _) rfl

/-- `^ n`: `n` copies of the systems and of the protocols. -/
example : True := means (many_secure.statement M n)
  (AC.ConstructsAgainst Set.univ Set.univ (AC.Converter.powS (WIRE M) n)
    (((relay M).pow n).comp ((pass M).pow n)) (AC.Converter.powS (BOX M) n) _ _ _ _ _) rfl

-- Generated definitions are sealed; faces, and the worlds claims compose by, are not.
run_cmd do
  let env ← Lean.getEnv
  let st (n : Lean.Name) := Lean.getReducibilityStatusCore env n
  unless [``relay, ``relay.alice.handler, ``WIRE, ``WIRE.res, ``relayC.corruptible].all (st · == .irreducible)
      && [``WIRE.H, ``relayC_adaptive.real].all (st · == .reducible) do
    Lean.logError "generated definitions are not sealed as they should be"

end ACLangTest.Protocol

end
