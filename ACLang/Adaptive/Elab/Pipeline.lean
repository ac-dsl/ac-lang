/-
# Pipelines over adaptive claims

What composing claims against adaptive corruption takes (`AdvSteps`): adversary structures closed
downwards and intersected, and `a ; b` by HLM Lemma 3(1), the second step's protocol on the first's
real world, its parties corruptible alike on both sides of the joint (S10).
-/
import ACLang.Elab.Pipeline
import ACLang.Adaptive.Elab.Protocol

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- `a ; b`, both against adaptive corruption. -/
def advSeq (p : Syntax) (a b : Part) (da db : Term) : CommandElabM Part := do
  -- HLM Lemma 3(1): the second step's protocol on the first's real world, the adversary
  -- structures intersected; the second step's blocking restated as `seq` reads it
  let some proto := b.protocol
    | throwErrorAt p[2]! "after `;` against adaptive corruption comes one claim"
  -- S10: a party is corruptible alike on both sides of the joint
  let modes (π : Name) := do
    let some i := (protocolExt.getState (← getEnv)).find? π | return #[]
    return i.corrupt.map fun (q, act, _) => (q, act)
  if let some pa := a.protocol then
    let (ma, mb) := (← modes pa, ← modes proto)
    for (q, act) in ma do
      if let some (_, act') := mb.find? (·.1 == q) then
        unless act == act' do
          throwErrorAt p "S10: `{q}` is corrupted {if act then "actively" else "passively"} \
            by `{pa}` but {if act' then "actively" else "passively"} by `{proto}`"
      else throwErrorAt p "S10: `{q}` is corruptible in `{pa}` but not in `{proto}`"
    for (q, _) in mb do
      unless ma.any (·.1 == q) do
        throwErrorAt p "S10: `{q}` is corruptible in `{proto}` but not in `{pa}`"
  let γ ← `(AC.Converter.comp (AC.Converter.par (ACLang.idle _) (AC.Converter.id _))
    (AC.Converter.comp (AC.Converter.relay (AC.Relabel.leftUnitor _)) $(b.zeta)))
  let mono (h : Term) (sub : Term) : CommandElabM Term :=
    `(AC.AdvConstructs.mono $h (ACLang.adaptive_le _ $sub) (fun _ _ => le_rfl) (fun _ _ => le_rfl))
  let h₁ ← mono a.proof (← `(Set.inter_subset_left))
  let h₂ ← mono (← `(ACLang.AdvConstructs.congr_block $(b.proof)
    (fun _ => AC.Converter.q_eq_q.1 (by sysq)) (fun _ => AC.Converter.Equiv.refl _)))
    (← `(Set.inter_subset_right))
  let dc ← `(ACLang.downClosed_inter $da $db)
  let proof ← `(AC.AdvConstructs.seq (γ := $γ) $dc $(← refTo (proto ++ `transparent)) $h₁ $h₂)
  let part : Part := { proof, assumed := a.assumed, target := b.target, zeta := b.zeta, adv := some dc, protocol := b.protocol }
  return part

/-- **Composing adaptive claims.** -/
def advSteps : AdvSteps where
  closed := `(ACLang.downClosed_downClosure _)
  inter da db := `(ACLang.downClosed_inter $da $db)
  seq := advSeq

end ACLang.Elab
