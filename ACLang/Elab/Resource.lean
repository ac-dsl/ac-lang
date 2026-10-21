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
import ACLang.Elab.Stmt
import ACLang.Elab.Emit

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-! ## Faces -/

/-- `N.F.Tag` and `N.F : CIface M`. -/
def genFace (N : Name) (M : Term) (binders : Array (TSyntax ``bracketedBinder)) (args : Array Term)
    (f : Face) : CommandElabM Unit := do
  let tagN := mkIdent (N ++ f.name ++ `Tag)
  let ctors ← f.questions.mapM fun q => `(Lean.Parser.Command.ctor| | $(mkIdent q.tag):ident)
  emit (← `(command| inductive $tagN where $ctors:ctor* deriving DecidableEq))
  let alt (rhs : Question → CommandElabM Term) : CommandElabM Term := do
    if f.questions.isEmpty then return ← `(fun i => nomatch i)
    let alts ← f.questions.mapM fun q => do
      let r ← rhs q
      `(matchAltExpr| | .$(mkIdent q.tag):ident => $r)
    `(fun $alts:matchAlt*)
  let (Q, A) := (← alt (payloadType ·.payload), ← alt (payloadType ·.answer))
  let instOf (t : Option Term) : CommandElabM Term := do
    `(inferInstanceAs (ACLang.CanHold $M $(← payloadType t)))
  let (instQ, instA) := (← alt (instOf ·.payload), ← alt (instOf ·.answer))
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (N ++ f.name)) $binders* : ACLang.CIface $M where
      Port := $tagN
      Q := $Q
      A := $A
      canQ := $instQ
      canA := $instA))
  let _ := args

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
  let M ← model
  let nameId : Ident := ⟨stx[1]!⟩
  let N := nameId.getId
  let params := stx[2]!.getArgs
  let mut held := it.fields.map (·.type)
  for f in it.faces do
    for q in f.questions do
      held := held ++ #[← payloadType q.payload, ← payloadType q.answer]
  let binders := params.map (⟨·⟩) ++ (← instBinders M params held stx[4]!)
  let args := (binderNames params).map fun n => (mkIdent n : Term)
  let faces := it.honest.push it.eve
  for f in faces do genFace N M binders args f
  -- references by root-qualified name: inside `def N`, a bare `N.res` would be a field of `N`
  let ns ← getCurrNamespace
  let app (n : Name) : CommandElabM Term := refTo (ns ++ N ++ n) args
  let H ← sumFaces (← it.honest.mapM (app ·.name))
  emit (← `(command| @[reducible] noncomputable def $(mkIdent (N ++ `H)) $binders* : ACLang.CIface $M := $H))
  let (appH, appE) := (← app `H, ← app `E)
  emit (← `(command| @[reducible] noncomputable def $(mkIdent (N ++ `O)) $binders* : ACLang.CIface $M :=
    ACLang.CIface.sum $appH $appE))
  let appO ← app `O
  -- the state
  let regTys ← it.fields.mapM fun f => `(ACLang.RegTy.of (C := $M) $(f.type))
  let Ts ← `([$regTys,*])
  let vars := it.fields.foldl (fun acc f => acc ++ patVars f.pat) #[]
  let state ← tupleOf (it.fields.map (·.pat))
  let mut initItems : Array (TSyntax `doElem) := #[]
  for f in it.fields do
    let (p, τ) := (f.pat, f.type)
    if f.draw then
      let d ← drawOf f.init
      initItems := initItems.push (← `(doElem| let $p:term ← ($d : ACLang.Eff _ $τ)))
    else
      initItems := initItems ++ (← letTyped p τ f.init)
  let initSeq ← mkSeq (initItems.push (← `(doElem| pure $state)))
  emit (← `(command|
    noncomputable def $(mkIdent (N ++ `init)) $binders* :
        ACLang.Eff (ACLang.CIface.empty (C := $M)) (ACLang.Vals ($Ts : List (ACLang.RegTy $M))) := do
      $initSeq:doSeq))
  -- the rules
  let ctx : Ctx := { fields := vars, state }
  let x ← fresh
  let mut alts : Array (TSyntax ``matchAlt) := #[]
  for h : fi in [0:faces.size] do
    let f := faces[fi]
    for q in f.questions do
      let rs := it.rules.filter fun r => r.face == f.name && r.tag == q.tag
      let rhs ← withRef q.ref <| genQuestion ctx f.name rs q x
      let inFace ← injTerm it.honest.size fi (← `(.$(mkIdent q.tag):ident))
      let pat ← if f.name == `E then `(Sum.inr .$(mkIdent q.tag):ident) else `(Sum.inl $inFace)
      -- the state's values, read with their declared types, then the fields as mutable locals
      let vs ← it.fields.mapM fun _ => fresh
      let reads ← (it.fields.zip vs).foldlM (init := #[]) fun acc (f, v) => do
        return acc ++ (← letTyped f.pat f.type v)
      let mutLets ← vars.mapM fun v => `(doElem| let mut $v:ident := $v)
      let seq ← mkSeq (reads ++ mutLets ++ rhs)
      -- the block's type, spelled out, so that its body is typed concretely
      let ty ← `($(← payloadType q.answer) × $(← it.fields.foldrM (fun f b => `($(f.type) × $b)) (← `(PUnit))))
      alts := alts.push (← `(matchAltExpr| | $pat, $x, $(← tupleOf vs) =>
        show ACLang.Eff _ $ty from do $seq:doSeq))
  emit (← `(command|
    noncomputable def $(mkIdent (N ++ `handler)) $binders* :
        ACLang.CIface.Handler (ACLang.CIface.empty (C := $M)) $appO $Ts :=
      fun j q v => match j, q, v with $alts:matchAlt*))
  let (appInit, appHandler) := (← app `init, ← app `handler)
  emit (← `(command|
    noncomputable def $(mkIdent (N ++ `res)) $binders* : AC.Resource (C := $M) ($appO).iface :=
      ACLang.CIface.Handler.res $appInit $appHandler))
  let appRes ← app `res
  emit (← `(command|
    noncomputable def $(mkIdent N) $binders* :
        AC.Converter (AC.Interface.empty (C := $M)) (($appH).iface ⊕ᵢ ($appE).iface) :=
      ($appRes).toConv.comp (AC.Converter.relay (ACLang.CIface.sumRelabel $appH $appE))))
  modifyEnv (resourceExt.addEntry · ((← getCurrNamespace) ++ N, stx))

end ACLang.Elab
