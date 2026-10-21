/-
# Converters

`genConvC` generates, from a converter's state and handlers, `N.init`, `N.handler` and
`N : Converter I.iface O.iface`, where `I` and `O` are the classical interfaces of its two faces: the
handlers are classical code. Protocols, blocking converters, simulators and reductions are all
generated through `genConv` (`ACLang.Elab.Dispatch`), which picks this or the quantum generator.
-/
import ACLang.Elab.View
import ACLang.Elab.Decl

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- **Generate a classical converter** `N : Converter I.iface O.iface` from its state and handlers. -/
def genConvC (N : Name) (inner outer : View) (fields : Array Field) (handlers : Array Handler)
    (ref : Syntax) (params : Array Syntax := #[]) (fill : Bool := false) :
    CommandElabM Unit := withRef ref do
  let (I, O) := (← inner.iface, ← outer.iface)
  let outLeaves ← outer.leaves
  let (answered, missing) ← matchHandlers outer handlers fill ref
  let held ← ((← inner.leaves) ++ outLeaves).foldlM (init := fields.map (·.type)) fun acc l => do
    return acc ++ #[← payloadType l.q.payload, ← payloadType l.q.answer]
  let d ← declCtx N params held ref
  let st ← cState d.M fields
  d.emitInitC fields st
  -- the handlers
  let x ← fresh
  let mut alts : Array (TSyntax ``matchAlt) := #[]
  for (l, h) in answered do
    let ctx : Ctx := { fields := st.vars, state := st.state, ask? := some (askIn inner h.party),
                       route? := some (routeIn inner h.party) }
    let body := bodyStmts h.stx[4]!
    unless endsInReply body do throwErrorAt h.stx "a handler's body ends with `reply`"
    let pat ← match optArg h.stx[2]! with
      | some p => letTyped ⟨p⟩ (← payloadType l.q.payload) x
      | none => pure #[]
    alts := alts.push (← altC fields st l.port x l.q.answer
      (pat ++ (← withRef h.stx <| genStmts ctx [] body.toList)))
  -- `skip`: every question no handler answers is answered with its answer type's `default`
  for l in missing do
    let vs ← fields.mapM fun _ => fresh
    alts := alts.push (← `(matchAltExpr| | $(l.port), _, $(← tupleOf vs) =>
      pure ((default : $(← payloadType l.q.answer)), $(← tupleOf vs))))
  if outLeaves.isEmpty then alts := alts.push (← `(matchAltExpr| | j, _, _ => nomatch j))
  emit (← `(command|
    noncomputable def $(mkIdent (N ++ `handler)) $(d.binders)* : ACLang.CIface.Handler $I $O $(st.Ts) :=
      fun j q v => match j, q, v with $alts:matchAlt*))
  emit (← `(command|
    noncomputable def $(mkIdent N) $(d.binders)* : AC.Converter (C := $(d.M)) ($I).iface ($O).iface :=
      ACLang.CIface.Handler.conv $(← d.app `init) $(← d.app `handler)))

end ACLang.Elab
