/-
# Declarations that hold quantum data

A resource or a converter that holds quantum data — a field, or a part of a question or an answer —
has hybrid faces (`QIface`), and its bodies are programs of the core (`ACLang.Quantum.Elab.Stmt`).

What is sealed is the bodies (`N.handle_*`, `N.init`), each with its equation (`N.handle_*_eq`, `N.init_eq`), by
which a proof opens it to its code. The resource `N.res`, its system `N` and a converter `N` are reducible:
they only dispatch ports to handlers, and a proof needs their state as a type (`(N.res).State` is
`ctx …` by reduction, not by unsealing) and their steps as the generated equations (`N.step_*`, `N.answer_*`).
-/
import ACLang.Quantum.Elab.Stmt
import ACLang.Elab.View
import ACLang.Elab.Decl

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-! ## Faces and state -/

/-- A hybrid face: `N.F.Tag`, and `N.F : QIface M`. -/
def genFaceQ (N : Name) (M : Term) (params : Array Syntax) (binders : Array (TSyntax ``bracketedBinder))
    (f : Face) : CommandElabM Unit := do
  let alt ← emitTags N f
  let sh (t : Option Term) := shapeOf M params t
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (N ++ f.name)) $binders* : ACLang.QIface $M where
      Port := $(mkIdent (N ++ f.name ++ `Tag))
      Q := $(← alt fun q => do (← sh q.payload).regList M)
      A := $(← alt fun q => do (← sh q.answer).regList M)
      QIn := $(← alt fun q => do listOf M (← sh q.payload).qus)
      QOut := $(← alt fun q => do listOf M (← sh q.answer).qus)))

/-- A declaration's fields, classical and quantum. -/
def splitFields (M : Term) (params : Array Syntax) (fields : Array Field) :
    CommandElabM (Array (Field × Bool) × Array Field × Array QVar) := do
  let qfs ← fields.mapM fun f => return (f, ← isQuantumType M params f.type)
  let qFields ← (qfs.filter (·.2)).mapM fun (f, _) => do
    unless f.pat.raw.isIdent do throwErrorAt f.pat "a quantum field is one name"
    return ({ name := f.pat.raw.getId, obj := f.type } : QVar)
  return (qfs, (qfs.filter (!·.2)).map (·.1), qFields)

/-- The classical parts of the questions, held. -/
def heldQ (M : Term) (params : Array Syntax) (qs : Array Question) : CommandElabM (Array Term) :=
  qs.flatMapM fun q => do return #[← (← shapeOf M params q.payload).clTy, ← (← shapeOf M params q.answer).clTy]

/-- `N.Fields` and `N.QFields`: the classical fields' register types and the quantum fields' objects, named
(reducible), so that every generated type, and a proof's state map, mention the same terms. -/
def DeclCtx.emitFieldsQ (d : DeclCtx) (env : QEnv) : CommandElabM QEnv := do
  emit (← `(command| @[reducible] noncomputable def $(mkIdent (d.N ++ `Fields)) $(d.binders)* :
    List (ACLang.RegTy $(d.M)) := $(← regTysOf d.M env.clFields)))
  emit (← `(command| @[reducible] noncomputable def $(mkIdent (d.N ++ `QFields)) $(d.binders)* :
    List $(d.M) := $(← listOf d.M (env.qFields.map (·.obj)))))
  return { env with fields? := some (← d.app `Fields, ← d.app `QFields) }

/-- A sealed body `N.n` and its equation `N.n_eq`, by which a proof opens it to its code. -/
def DeclCtx.emitBody (d : DeclCtx) (n : Name) (ty body : Term) : CommandElabM Unit := do
  emit (← `(command| noncomputable def $(mkIdent (d.N ++ n)) $(d.binders)* : $ty := $body))
  emit (← `(command| theorem $(mkIdent (d.N ++ n.appendAfter "_eq")) $(d.binders)* :
    $(← d.app n) = ($body : $ty) := rfl))

/-- `N.init`: the state prepared, as a program; and the state's object. -/
def DeclCtx.emitInitQ (d : DeclCtx) (qfs : Array (Field × Bool)) (env : QEnv) : CommandElabM Term := do
  let S ← `(ACLang.ctx $(← stateList env))
  d.emitBody `init
    (← `(AC.Prog (AC.Interface.empty (C := $(d.M))) (CategoryTheory.MonoidalCategoryStruct.tensorUnit $(d.M)) $S))
    (← `(ACLang.QCode.toProg $(← genInitQ d.M qfs env.clFields 0 #[]) fun vals =>
        AC.Prog.ret (ACLang.writeAll [] $(← env.qf) $(← env.Ts) vals)))
  return S

/-- The quantum values a pattern binds, with the payload's quantum parts, before the quantum fields. -/
def bindQ (pay : Shape) (qn : Array Syntax) (qFields : Array QVar) : Array QVar :=
  (qn.zip pay.qus).map (fun (n, o) => ({ name := n.getId, obj := o } : QVar)) ++ qFields

/-! ## Resources -/

/-- Does a declaration hold quantum data: a field, or a part of a question or an answer? -/
def holdsQuantum (M : Term) (params : Array Syntax) (fields : Array Field) (qs : Array Question) :
    CommandElabM Bool := do
  if acspec.hybrid.get (← getOptions) then return true
  for f in fields do if ← isQuantumType M params f.type then return true
  for q in qs do
    for t in #[q.payload, q.answer] do
      if !(← shapeOf M params t).isClassical then return true
  return false

/-- **Elaborate a resource that holds quantum data**: its faces hybrid, its rules programs; with `facesOf := B`,
on `B`'s faces. -/
def elabResourceQ (stx : Syntax) (it : Items) (facesOf : Option Name := none) : CommandElabM Unit := do
  let (M, params) := (← model, stx[2]!.getArgs)
  let (qfs, cl, qFields) ← splitFields M params it.fields
  let d ← declCtx stx[1]!.getId params (cl.map (·.type) ++ (← heldQ M params (it.faces.flatMap (·.questions))))
    stx[4]!
  let faces := it.honest.push it.eve
  for f in faces do
    match facesOf with
    | some B => aliasFace d B f `ACLang.QIface
    | none => genFaceQ d.N M params d.binders f
  let (H, E, O) ← d.emitFaces `ACLang.QIface it.honest
  let env0 ← d.emitFieldsQ { M, params, Γ := #[], qFields, clFields := cl, answer := {}, hybridOut := true }
  let S ← d.emitInitQ qfs env0
  -- the rules: tried in order, a guarded one falling through to the next
  let mut alts : Array (TSyntax ``matchAlt) := #[]
  let mut mcAlts : Array (TSyntax ``matchAlt) := #[]
  let mut mqAlts : Array (TSyntax ``matchAlt) := #[]
  let mut eqs : Array (Name × Term × Term) := #[]
  for h : fi in [0:faces.size] do
    let f := faces[fi]
    for q in f.questions do
      let rs := it.rules.filter fun r => r.face == f.name && r.tag == q.tag
      let (pay, ans) := (← shapeOf M params q.payload, ← shapeOf M params q.answer)
      -- the handler holds its footprint alone: the fields its rules name
      let (mc, mq, ro, own, held) ← footprint cl qFields
        (rs.flatMap fun r => r.body ++ (r.guard.map (·.raw)).toArray)
      let env := { env0 with answer := ans, clFields := own, roFields := ro, qFields := held }
      let (rs, covered) ← rulesFor f.name rs q
      let (hty, hfn) ← withRef q.ref <| handlerF env pay (← `(AC.Interface.empty (C := $M))) mc mq fun v => do
        let last ← if covered then pure none
          else some <$> genReplyCore { env with Γ := env.Γ ++ held } q.ref (← `(())) #[]
        rs.foldrM (init := last) (fun r next => do
          let (c, qn) ← pay.split r.pat r.ref
          let body ← `(let $c:term := $v; $(← genQ { env with Γ := bindQ pay qn held } r.body.toList none))
          match r.guard, next with
          | some g, some next => `(if $g then $body else $next)
          | _, _ => pure body) <&> (·.get!)
      -- the handler of this port, a definition of its own
      let hn := Name.mkSimple s!"handle_{f.name}_{q.tag}"
      d.emitBody hn hty hfn
      let port ← resourcePort it.honest.size fi f q
      eqs := eqs.push (Name.mkSimple s!"step_{f.name}_{q.tag}", port, ← stepF env pay mc mq (← d.app hn))
      alts := alts.push (← `(matchAltExpr| | $port => $(← d.app hn)))
      mcAlts := mcAlts.push (← `(matchAltExpr| | $port => $mc))
      mqAlts := mqAlts.push (← `(matchAltExpr| | $port => $mq))
  if alts.isEmpty then
    alts := alts.push (← `(matchAltExpr| | j => nomatch j))
    mcAlts := mcAlts.push (← `(matchAltExpr| | j => nomatch j))
    mqAlts := mqAlts.push (← `(matchAltExpr| | j => nomatch j))
  -- the resource as data (`N.hres`), and the resource it stands for (`N.res`)
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (d.N ++ `hres)) $(d.binders)* : ACLang.HRes ($O) where
      Ts := $(← d.app `Fields)
      qf := $(← d.app `QFields)
      init := ($(← d.app `init)).eval
      mc := fun j => match j with $mcAlts:matchAlt*
      mq := fun j => match j with $mqAlts:matchAlt*
      handle := fun j => match j with $alts:matchAlt*))
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (d.N ++ `res)) $(d.binders)* : AC.Resource (C := $M) ($O).iface :=
      ($(← d.app `hres)).res))
  -- its state, as an equation, so that a proof can name it without unfolding the resource
  emit (← `(command| theorem $(mkIdent (d.N ++ `State_eq)) $(d.binders)* : ($(← d.app `res)).State = $S := rfl))
  -- one equation per port, so that a proof rewrites a step to its handler without unfolding the resource
  for (nm, port, rhs) in eqs do
    emit (← `(command|
      theorem $(mkIdent (d.N ++ nm)) $(d.binders)* : ($(← d.app `res)).step $port = $rhs := rfl))
  d.emitSystem `ACLang.QIface H E stx (reducible := true)
  modifyEnv (quantumExt.addEntry · (d.ns ++ d.N, ()))

/-! ## Converters -/

/-- **Generate a converter that holds quantum data**, or sits on hybrid faces:
`N : Converter I O`, its handlers programs of the core. -/
def genConvQ (N : Name) (inner outer : View) (fields : Array Field) (handlers : Array Handler)
    (ref : Syntax) (params : Array Syntax) (fill : Bool) : CommandElabM Unit := do
  let M ← model
  let (I, O) := (← inner.core, ← outer.core)
  let (answered, missing) ← matchHandlers outer handlers fill ref
  let (qfs, cl, qFields) ← splitFields M params fields
  let shapes (l : Leaf) : CommandElabM (Shape × Shape) :=
    return (← shapeOf M params l.q.payload, ← shapeOf M params l.q.answer)
  let d ← declCtx N params (cl.map (·.type) ++
    (← heldQ M params (((← inner.leaves) ++ (← outer.leaves)).map (·.q)))) ref
  let env0 ← d.emitFieldsQ
    { M, params, Γ := #[], qFields, clFields := cl, answer := {}, hybridOut := false, inner? := some I }
  let S ← d.emitInitQ qfs env0
  let mut alts : Array (TSyntax ``matchAlt) := #[]
  let mut halts : Array (TSyntax ``matchAlt) := #[]
  let mut eqs : Array (Name × Term × Term) := #[]
  for (l, h) in answered do
    let ask (addr : Syntax) : CommandElabM (Option Ask) := do
      let some l' ← inner.resolve addr addr.getId.components h.party | return none
      let (p, a) ← shapes l'
      return some { port := l'.port, hybrid := l'.hybrid, payload := p, answer := a }
    let (pay, ans) ← shapes l
    let env := { env0 with answer := ans, hybridOut := l.hybrid, ask? := some ask }
    let body := bodyStmts h.stx[4]!
    let (hty, hfn) ← withRef h.stx <| handlerQ env pay I fun v => do
      let (c, qn) ← pay.split (optArg h.stx[2]!) h.stx
      `(let $c:term := $v; $(← genQ { env with Γ := bindQ pay qn qFields } body.toList none))
    let hn := Name.mkSimple ("handle_" ++ "_".intercalate (l.path.map toString))
    d.emitBody hn hty hfn
    let prog ← answerQ env l.hybrid pay (← d.app hn)
    eqs := eqs.push (Name.mkSimple ("answer_" ++ "_".intercalate (l.path.map toString)), l.port, prog)
    alts := alts.push (← `(matchAltExpr| | $(l.port) => $prog))
    halts := halts.push (← `(matchAltExpr| | $(l.port) => $(← d.app hn)))
  -- `skip`: answered with the answer type's `default`
  for l in missing do
    let (pay, ans) ← shapes l
    unless pay.isClassical && ans.isClassical do
      throwErrorAt ref "`{l.path}` carries quantum data, so a handler answers it"
    let env := { env0 with answer := ans, hybridOut := l.hybrid, Γ := qFields }
    let prog ← wrapQ env l.hybrid pay fun _ => do genReplyCore env ref (← `(default)) #[]
    alts := alts.push (← `(matchAltExpr| | $(l.port) => $prog))
  if alts.isEmpty then alts := alts.push (← `(matchAltExpr| | j => nomatch j))
  -- between two hybrid faces, every port with a handler: the converter as data (`N.hconv`), and the
  -- converter it stands for
  let face? : View → Option Term
    | .face _ _ _ i true | .sum #[(_, .face _ _ _ i true)] => some i
    | _ => none
  let faces? : Option (Term × Term) := match face? inner, face? outer with
    | some iI, some iO => if missing.isEmpty && !halts.isEmpty then some (iI, iO) else none
    | _, _ => none
  if let some (iI, iO) := faces? then
    emit (← `(command|
      @[reducible] noncomputable def $(mkIdent (N ++ `hconv)) $(d.binders)* : ACLang.HConv $iI $iO where
        Ts := $(← d.app `Fields)
        qf := $(← d.app `QFields)
        init := ($(← d.app `init)).eval
        handle := fun j => match j with $halts:matchAlt*))
    emit (← `(command|
      @[reducible] noncomputable def $(mkIdent N) $(d.binders)* : AC.Converter (C := $M) $I $O :=
        ($(← d.app `hconv)).conv))
  else
    emit (← `(command|
      @[reducible] noncomputable def $(mkIdent N) $(d.binders)* : AC.Converter (C := $M) $I $O where
        State := $S
        init := ($(← d.app `init)).eval
        answer := fun j => match j with $alts:matchAlt*))
  emit (← `(command|
    theorem $(mkIdent (N ++ `State_eq)) $(d.binders)* : ($(← refTo (d.ns ++ d.N) d.args)).State = $S := rfl))
  for (nm, port, rhs) in eqs do
    emit (← `(command|
      theorem $(mkIdent (N ++ nm)) $(d.binders)* : ($(← refTo (d.ns ++ d.N) d.args)).answer $port = $rhs := rfl))

end ACLang.Elab
