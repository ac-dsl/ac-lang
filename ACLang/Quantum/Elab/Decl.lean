/-
# Declarations that hold quantum data

A resource or a converter that holds quantum data — a field, or a part of a question or an answer —
has hybrid faces (`QIface`), and its bodies are programs of the core (`ACLang.Quantum.Elab.Stmt`).
-/
import ACLang.Quantum.Elab.Stmt
import ACLang.Elab.View

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-! ## Resources -/

/-- A hybrid face: `N.F.Tag`, and `N.F : QIface M`. -/
def genFaceQ (N : Name) (M : Term) (params : Array Syntax) (binders : Array (TSyntax ``bracketedBinder))
    (f : Face) : CommandElabM Unit := do
  let tagN := mkIdent (N ++ f.name ++ `Tag)
  let ctors ← f.questions.mapM fun q => `(Lean.Parser.Command.ctor| | $(mkIdent q.tag):ident)
  emit (← `(command| inductive $tagN where $ctors:ctor* deriving DecidableEq))
  let alt (rhs : Question → CommandElabM Term) : CommandElabM Term := do
    if f.questions.isEmpty then return ← `(fun i => nomatch i)
    `(fun $(← f.questions.mapM fun q => do `(matchAltExpr| | .$(mkIdent q.tag):ident => $(← rhs q))):matchAlt*)
  let sh (t : Option Term) := shapeOf M params t
  let inst (t : Option Term) : CommandElabM Term := do
    `(inferInstanceAs (ACLang.CanHold $M $(← (← sh t).clTy)))
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (N ++ f.name)) $binders* : ACLang.QIface $M where
      Port := $tagN
      Q := $(← alt fun q => do (← sh q.payload).clTy)
      A := $(← alt fun q => do (← sh q.answer).clTy)
      QIn := $(← alt fun q => do listOf (← sh q.payload).qus)
      QOut := $(← alt fun q => do listOf (← sh q.answer).qus)
      canQ := $(← alt (inst ·.payload))
      canA := $(← alt (inst ·.answer))))

/-- Does a declaration hold quantum data: a field, or a part of a question or an answer? -/
def holdsQuantum (M : Term) (params : Array Syntax) (fields : Array Field) (qs : Array Question) :
    CommandElabM Bool := do
  for f in fields do if ← isQuantumType M params f.type then return true
  for q in qs do
    for t in #[q.payload, q.answer] do
      if !(← shapeOf M params t).isClassical then return true
  return false

/-- **Elaborate a resource that holds quantum data**: its faces hybrid, its rules programs. -/
def elabResourceQ (stx : Syntax) (it : Items) : CommandElabM Unit := do
  let M ← model
  let N := stx[1]!.getId
  let params := stx[2]!.getArgs
  let qfs ← it.fields.mapM fun f => return (f, ← isQuantumType M params f.type)
  let cl := (qfs.filter (!·.2)).map (·.1)
  let qFields ← (qfs.filter (·.2)).mapM fun (f, _) => do
    unless f.pat.raw.isIdent do throwErrorAt f.pat "a quantum field is one name"
    return ({ name := f.pat.raw.getId, obj := f.type } : QVar)
  let mut held := cl.map (·.type)
  for f in it.faces do
    for q in f.questions do
      held := held ++ #[← (← shapeOf M params q.payload).clTy, ← (← shapeOf M params q.answer).clTy]
  let binders := params.map (⟨·⟩) ++ (← instBinders M params held stx[4]!)
  let args := (binderNames params).map fun n => (mkIdent n : Term)
  let faces := it.honest.push it.eve
  for f in faces do genFaceQ N M params binders f
  let ns ← getCurrNamespace
  let app (n : Name) : CommandElabM Term := refTo (ns ++ N ++ n) args
  let H ← nestR (← it.honest.mapM (app ·.name)) (fun a b => `(ACLang.QIface.sum $a $b))
    (← `(ACLang.QIface.empty))
  emit (← `(command| @[reducible] noncomputable def $(mkIdent (N ++ `H)) $binders* : ACLang.QIface $M := $H))
  let (appH, appE) := (← app `H, ← app `E)
  emit (← `(command| @[reducible] noncomputable def $(mkIdent (N ++ `O)) $binders* : ACLang.QIface $M :=
    ACLang.QIface.sum $appH $appE))
  let appO ← app `O
  let env0 : QEnv := { M, params, Γ := #[], qFields, clFields := cl, answer := {}, hybridOut := true }
  let S ← `(ACLang.ctx $(← stateList env0))
  let init ← genInitQ M qfs cl 0 #[]
  emit (← `(command|
    noncomputable def $(mkIdent (N ++ `init)) $binders* :
        AC.Prog (AC.Interface.empty (C := $M)) (CategoryTheory.MonoidalCategoryStruct.tensorUnit $M) $S :=
      $init))
  -- the rules
  let mut alts : Array (TSyntax ``matchAlt) := #[]
  for h : fi in [0:faces.size] do
    let f := faces[fi]
    for q in f.questions do
      let rs := it.rules.filter fun r => r.face == f.name && r.tag == q.tag
      let (pay, ans) := (← shapeOf M params q.payload, ← shapeOf M params q.answer)
      let env := { env0 with answer := ans }
      let prog ← withRef q.ref <| wrapQ env true pay fun v => do
        let mut prog : Option Term := none
        if rs.isEmpty || rs.back!.guard.isSome then
          unless ans.parts.isEmpty do
            throwErrorAt q.ref "S13: the answer to `{q.tag}` carries data, so some rule must answer it               in every state; give its last rule no `requires`"
          prog := some (← genReplyCore { env with Γ := env.Γ ++ qFields } q.ref (← `(())) #[])
        for r in rs.reverse do
          unless endsInReply r.body do throwErrorAt r.ref "a rule's body ends with `reply`"
          let (c, qn) ← pay.split r.pat r.ref
          let Γ := (qn.zip pay.qus).map (fun (n, o) => ({ name := n.getId, obj := o } : QVar)) ++ qFields
          let body ← genQ { env with Γ } r.body.toList none
          let body ← `(let $c:term := $v; $body)
          prog := some <| ← match r.guard, prog with
            | some g, some next => `(if $g then $body else $next)
            | _, _ => pure body
        let some p := prog | throwError "internal"
        return p
      let inFace ← injTerm it.honest.size fi (← `(.$(mkIdent q.tag):ident))
      let pat ← if f.name == `E then `(Sum.inr .$(mkIdent q.tag):ident) else `(Sum.inl $inFace)
      alts := alts.push (← `(matchAltExpr| | $pat => ($prog).eval))
  if alts.isEmpty then alts := alts.push (← `(matchAltExpr| | j => nomatch j))
  emit (← `(command|
    noncomputable def $(mkIdent (N ++ `res)) $binders* : AC.Resource (C := $M) ($appO).iface where
      State := $S
      init := ($(← app `init)).eval
      step := fun j => match j with $alts:matchAlt*))
  emit (← `(command|
    noncomputable def $(mkIdent N) $binders* :
        AC.Converter (AC.Interface.empty (C := $M)) (($appH).iface ⊕ᵢ ($appE).iface) :=
      ($(← app `res)).toConv.comp (AC.Converter.relay (ACLang.QIface.sumRelabel $appH $appE))))
  modifyEnv (resourceExt.addEntry · (ns ++ N, stx))
  modifyEnv (quantumExt.addEntry · (ns ++ N))

/-! ## Converters -/

/-- **Generate a converter that holds quantum data**, or sits on hybrid faces:
`N : Converter I O`, its handlers programs of the core. -/
def genConvQ (N : Name) (inner outer : View) (fields : Array Field) (handlers : Array Handler)
    (ref : Syntax) (params : Array Syntax) (fill : Bool) : CommandElabM Unit := do
  let M ← model
  let (I, O) := (← inner.core, ← outer.core)
  let (answered, missing) ← matchHandlers outer handlers fill ref
  let qfs ← fields.mapM fun f => return (f, ← isQuantumType M params f.type)
  let cl := (qfs.filter (!·.2)).map (·.1)
  let qFields ← (qfs.filter (·.2)).mapM fun (f, _) => do
    unless f.pat.raw.isIdent do throwErrorAt f.pat "a quantum field is one name"
    return ({ name := f.pat.raw.getId, obj := f.type } : QVar)
  let shapes (l : Leaf) : CommandElabM (Shape × Shape) :=
    return (← shapeOf M params l.q.payload, ← shapeOf M params l.q.answer)
  let mut held := cl.map (·.type)
  for l in (← inner.leaves) ++ (← outer.leaves) do
    let (p, a) ← shapes l
    held := held ++ #[← p.clTy, ← a.clTy]
  let binders : Array (TSyntax ``bracketedBinder) := params.map (⟨·⟩) ++ (← instBinders M params held ref)
  let args := (binderNames params).map fun n => (mkIdent n : Term)
  let env0 : QEnv :=
    { M, params, Γ := #[], qFields, clFields := cl, answer := {}, hybridOut := false, inner? := some I }
  let S ← `(ACLang.ctx $(← stateList env0))
  emit (← `(command|
    noncomputable def $(mkIdent (N ++ `init)) $binders* :
        AC.Prog (AC.Interface.empty (C := $M)) (CategoryTheory.MonoidalCategoryStruct.tensorUnit $M) $S :=
      $(← genInitQ M qfs cl 0 #[])))
  let mut alts : Array (TSyntax ``matchAlt) := #[]
  for (l, h) in answered do
    let ask (addr : Syntax) : CommandElabM (Option Ask) := do
      let some l' ← inner.resolve addr addr.getId.components h.party | return none
      let (p, a) ← shapes l'
      return some { port := l'.port, hybrid := l'.hybrid, payload := p, answer := a }
    let (pay, ans) ← shapes l
    let env := { env0 with answer := ans, hybridOut := l.hybrid, ask? := some ask }
    let body := bodyStmts h.stx[4]!
    unless endsInReply body do throwErrorAt h.stx "a handler's body ends with `reply`"
    let prog ← withRef h.stx <| wrapQ env l.hybrid pay fun v => do
      let (c, qn) ← pay.split (optArg h.stx[2]!) h.stx
      let Γ := (qn.zip pay.qus).map (fun (n, o) => ({ name := n.getId, obj := o } : QVar)) ++ qFields
      `(let $c:term := $v; $(← genQ { env with Γ } body.toList none))
    alts := alts.push (← `(matchAltExpr| | $(l.port) => $prog))
  -- `skip`: answered with the answer type's `default`
  for l in missing do
    let (pay, ans) ← shapes l
    unless pay.isClassical && ans.isClassical do
      throwErrorAt ref "`{l.path}` carries quantum data, so a handler answers it"
    let env := { env0 with answer := ans, hybridOut := l.hybrid, Γ := qFields }
    let prog ← wrapQ env l.hybrid pay fun _ => do genReplyCore env ref (← `(default)) #[]
    alts := alts.push (← `(matchAltExpr| | $(l.port) => $prog))
  if alts.isEmpty then alts := alts.push (← `(matchAltExpr| | j => nomatch j))
  let ns ← getCurrNamespace
  emit (← `(command|
    noncomputable def $(mkIdent N) $binders* : AC.Converter (C := $M) $I $O where
      State := $S
      init := ($(← refTo (ns ++ N ++ `init) args)).eval
      answer := fun j => match j with $alts:matchAlt*))

end ACLang.Elab
