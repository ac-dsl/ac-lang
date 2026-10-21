/-
# Resources

`resource N (params) where …` becomes, in the file's model `M`:

| generated | is |
|---|---|
| `N.F.Tag` | the questions of face `F`, as an inductive |
| `N.F : CIface M` | face `F`: at each question, the types of its payload and its answer |
| `N.H`, `N.O` | the honest faces side by side; all faces, `E` last |
| `N.init`, `N.handler` | the state's preparation and the rules, as classical code |
| `N.res` | the resource, `CIface.Handler.res N.init N.handler` |
| `N` | the system of the core it is: `Converter ∅ (N.H.iface ⊕ᵢ N.E.iface)` |

A question is answered by its rules, tried in order; a guarded rule ends in `reply`, so a guard is an
early exit. A question with a bare answer that no rule matches is answered with it; one whose answer
carries data must be answered in every state (**S13**).

**The model's instances are read off the declaration.** Every type the resource holds that mentions a
parameter needs `CanHold M τ`; a parameter drawn uniformly, `Fintype` and `Nonempty`; a parameter
used as a table key or tested for membership, `DecidableEq`. They become instance arguments of every
generated definition, so a user of `N` at a concrete model and types never sees them.
-/
import ACLang.Elab.Decl

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-! ## The answer to one question -/

/-- A question answered by its rules, tried in order. -/
def genQuestion (ctx : Ctx) (face : Name) (rules : Array Rule) (q : Question) (x : Ident) :
    CommandElabM (Array (TSyntax `doElem)) := do
  let τ ← payloadType q.payload
  let mut items : Array (TSyntax `doElem) := #[]
  let mut covered := false
  for r in rules do
    unless endsInReply r.body do throwErrorAt r.ref "a rule's body ends with `reply`"
    for s in r.body do
      for rp in collectKind ``AcSpec.sReply s do
        unless splitDotted rp[1]!.getId == some (face, q.reply) do
          throwErrorAt rp[1]! "this question is answered with `{face}.{q.reply}`"
    if let some p := r.pat then items := items ++ (← letTyped p τ x)
    let body ← genStmts ctx [] r.body.toList
    match r.guard with
    | none => items := items ++ body; covered := true; break
    | some g => items := items.push (← `(doElem| if $g then $(← mkSeq body)))
  unless covered do
    if q.answer.isSome then
      throwErrorAt q.ref "S13: the answer to `{q.tag}` carries data, so some rule must answer it in \
        every state; give its last rule no `requires`"
    items := items.push (← `(doElem| return ((), $(ctx.state))))
  return items

/-! ## The resource -/

/-- A resource's items, read and checked: an honest face, and a declared question for every rule. -/
def readResource (stx : Syntax) : CommandElabM Items := do
  let it ← readItems stx[4]!.getArgs
  if it.honest.isEmpty then throwErrorAt stx "a resource has at least one honest face"
  for r in it.rules do
    unless it.faces.any (fun f => f.name == r.face && f.questions.any (·.tag == r.tag)) do
      throwErrorAt r.ref "no question `{r.face}.{r.tag}` is declared"
  return it

/-- **Elaborate `resource N (params) where …`**, classically: its rules are classical code. -/
def elabResourceC (stx : Syntax) (it : Items) : CommandElabM Unit := do
  let held ← it.faces.foldlM (init := it.fields.map (·.type)) fun acc f => do
    return acc ++ (← f.questions.flatMapM fun q => do return #[← payloadType q.payload, ← payloadType q.answer])
  let d ← declCtx stx[1]!.getId stx[2]!.getArgs held stx[4]!
  let faces := it.honest.push it.eve
  for f in faces do genFace d.N d.M d.binders f
  let (H, E, O) ← d.emitFaces `ACLang.CIface it.honest
  let st ← cState d.M it.fields
  d.emitInitC it.fields st
  -- the rules
  let ctx : Ctx := { fields := st.vars, state := st.state }
  let x ← fresh
  let mut alts : Array (TSyntax ``matchAlt) := #[]
  for h : fi in [0:faces.size] do
    let f := faces[fi]
    for q in f.questions do
      let rs := it.rules.filter fun r => r.face == f.name && r.tag == q.tag
      alts := alts.push (← altC it.fields st (← resourcePort it.honest.size fi f q) x q.answer
        (← withRef q.ref <| genQuestion ctx f.name rs q x))
  emit (← `(command|
    noncomputable def $(mkIdent (d.N ++ `handler)) $(d.binders)* :
        ACLang.CIface.Handler (ACLang.CIface.empty (C := $(d.M))) $O $(st.Ts) :=
      fun j q v => match j, q, v with $alts:matchAlt*))
  emit (← `(command|
    noncomputable def $(mkIdent (d.N ++ `res)) $(d.binders)* : AC.Resource (C := $(d.M)) ($O).iface :=
      ACLang.CIface.Handler.res $(← d.app `init) $(← d.app `handler)))
  d.emitSystem `ACLang.CIface H E stx

end ACLang.Elab
