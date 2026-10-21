/-
# Converters

`genConvC` generates, from a converter's state and handlers, `N.init`, `N.handler` and
`N : Converter I.iface O.iface`, where `I` and `O` are the classical interfaces of its two faces: the
handlers are classical code. Protocols, blocking converters, simulators and reductions are all
generated through `genConv` (`ACLang.Elab.Dispatch`), which picks this or the quantum generator.
-/
import ACLang.Elab.View
import ACLang.Elab.Stmt

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- **Generate a classical converter** `N : Converter I.iface O.iface` from its state and handlers. -/
def genConvC (N : Name) (inner outer : View) (fields : Array Field) (handlers : Array Handler)
    (ref : Syntax) (params : Array Syntax := #[]) (fill : Bool := false) :
    CommandElabM Unit := withRef ref do
  let M ← model
  let (I, O) := (← inner.iface, ← outer.iface)
  let outLeaves ← outer.leaves
  let (answered, missing) ← matchHandlers outer handlers fill ref
  -- the instance arguments, read off what the converter holds
  let mut held := fields.map (·.type)
  for l in (← inner.leaves) ++ outLeaves do
    held := held ++ #[← payloadType l.q.payload, ← payloadType l.q.answer]
  let binders : Array (TSyntax ``bracketedBinder) :=
    params.map (⟨·⟩) ++ (← instBinders M params held ref)
  let args := (binderNames params).map fun n => (mkIdent n : Term)
  let regTys ← fields.mapM fun f => `(ACLang.RegTy.of (C := $M) $(f.type))
  let Ts ← `([$regTys,*])
  let vars := fields.foldl (fun acc f => acc ++ patVars f.pat) #[]
  let state ← tupleOf (fields.map (·.pat))
  -- preparation
  let mut initItems : Array (TSyntax `doElem) := #[]
  for f in fields do
    if f.draw then
      let d ← drawOf f.init
      initItems := initItems.push (← `(doElem| let $(f.pat):term ← ($d : ACLang.Eff _ $(f.type))))
    else initItems := initItems ++ (← letTyped f.pat f.type f.init)
  let initSeq ← mkSeq (initItems.push (← `(doElem| pure $state)))
  emit (← `(command|
    noncomputable def $(mkIdent (N ++ `init)) $binders* :
        ACLang.Eff (ACLang.CIface.empty (C := $M)) (ACLang.Vals ($Ts : List (ACLang.RegTy $M))) := do
      $initSeq:doSeq))
  -- the handlers
  let x ← fresh
  let mut alts : Array (TSyntax ``matchAlt) := #[]
  for (l, h) in answered do
    let ctx : Ctx := { fields := vars, state, ask? := some (askIn inner h.party),
                       route? := some (routeIn inner h.party) }
    let body := bodyStmts h.stx[4]!
    unless endsInReply body do throwErrorAt h.stx "a handler's body ends with `reply`"
    let τQ ← payloadType l.q.payload
    let pat ← match optArg h.stx[2]! with
      | some p => letTyped ⟨p⟩ τQ x
      | none => pure #[]
    let vs ← fields.mapM fun _ => fresh
    let reads ← (fields.zip vs).foldlM (init := #[]) fun acc (f, v) => do
      return acc ++ (← letTyped f.pat f.type v)
    let mutLets ← vars.mapM fun v => `(doElem| let mut $v:ident := $v)
    let seq ← mkSeq (reads ++ mutLets ++ pat ++ (← withRef h.stx <| genStmts ctx [] body.toList))
    let ty ← `($(← payloadType l.q.answer) × $(← fields.foldrM (fun f b => `($(f.type) × $b)) (← `(PUnit))))
    alts := alts.push (← `(matchAltExpr| | $(l.port), $x, $(← tupleOf vs) =>
      show ACLang.Eff _ $ty from do $seq:doSeq))
  -- `skip`: every question no handler answers is answered with its answer type's `default`
  for l in missing do
    let vs ← fields.mapM fun _ => fresh
    alts := alts.push (← `(matchAltExpr| | $(l.port), _, $(← tupleOf vs) =>
      pure ((default : $(← payloadType l.q.answer)), $(← tupleOf vs))))
  if outLeaves.isEmpty then alts := alts.push (← `(matchAltExpr| | j, _, _ => nomatch j))
  emit (← `(command|
    noncomputable def $(mkIdent (N ++ `handler)) $binders* : ACLang.CIface.Handler $I $O $Ts :=
      fun j q v => match j, q, v with $alts:matchAlt*))
  let ns ← getCurrNamespace
  let (init, handler) := (← refTo (ns ++ N ++ `init) args, ← refTo (ns ++ N ++ `handler) args)
  emit (← `(command|
    noncomputable def $(mkIdent N) $binders* : AC.Converter (C := $M) ($I).iface ($O).iface :=
      ACLang.CIface.Handler.conv $init $handler))

end ACLang.Elab
