/-
# Declarations that hold quantum data

A resource or a converter that holds quantum data — a field, or a part of a question or an answer —
has hybrid faces (`QIface`), and compiles to one flat hybrid system (`ACLang.HSystem`) whose
classical state is a single register `AC.reg M N.State` and whose quantum state is a single object
`N.Q`.

What is sealed is the bodies (`N.handle_*`, `N.init`), each with its equation (`N.handle_*_eq`,
`N.init_eq`), by which a proof opens it to its `HProg`. The flat system `N.hsys`, resource `N.res`,
system `N`, and converter `N` are reducible so proofs reduce states and dispatch ports cleanly.
-/
import ACLang.Quantum.Elab.Stmt
import ACLang.Quantum.Fusion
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
  let inst (t : Option Term) : CommandElabM Term := do
    `(inferInstanceAs (ACLang.CanHold $M $(← (← sh t).clTy)))
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (N ++ f.name)) $binders* : ACLang.QIface $M where
      Port := $(mkIdent (N ++ f.name ++ `Tag))
      Q := $(← alt fun q => do (← sh q.payload).clTy)
      qIn := $(← alt fun q => do (← sh q.payload).qOpt M)
      A := $(← alt fun q => do (← sh q.answer).clTy)
      qOut := $(← alt fun q => do (← sh q.answer).qOpt M)
      canQ := $(← alt fun q => inst q.payload)
      canA := $(← alt fun q => inst q.answer)))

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

/-- A sealed body `N.n` and its equation `N.n_eq`, by which a proof opens it to its `HProg`. -/
def DeclCtx.emitBody (d : DeclCtx) (n : Name) (ty body : Term) : CommandElabM Unit := do
  emit (← `(command| noncomputable def $(mkIdent (d.N ++ n)) $(d.binders)* : $ty := $body))
  emit (← `(command| theorem $(mkIdent (d.N ++ n.appendAfter "_eq")) $(d.binders)* :
    $(← d.app n) = ($body : $ty) := rfl))

/-- Emit `N.State` (structure or `Unit` or alias of `B.State`), its `CanHold` instance, and `N.Q`. -/
def DeclCtx.emitStateQ (d : DeclCtx) (params : Array Syntax) (cl : Array Field) (qFields : Array QVar)
    (facesOf : Option Name := none) : CommandElabM (StateFmt × Term) := do
  let paramBinders : Array (TSyntax ``bracketedBinder) := params.map (⟨·⟩)
  let stateFmt : StateFmt ←
    if let some B := facesOf then
      emit (← `(command|
        @[reducible] def $(mkIdent (d.N ++ `State)) $paramBinders* : Type :=
          $(← refTo (B ++ `State) d.args)))
      let stTy ← d.app `State
      if cl.isEmpty then pure .unit
      else if cl.all (·.pat.raw.isIdent) then pure (.struct stTy)
      else pure (.tuple stTy)
    else if cl.isEmpty then
      emit (← `(command|
        @[reducible] def $(mkIdent (d.N ++ `State)) $paramBinders* : Type := Unit))
      pure .unit
    else if cl.all (·.pat.raw.isIdent) then
      let fDecls ← cl.mapM fun f =>
        `(Lean.Parser.Command.structExplicitBinder| ($(mkIdent f.pat.raw.getId) : $(f.type)))
      emit (← `(command|
        structure $(mkIdent (d.N ++ `State)) $paramBinders* where
          $fDecls:structExplicitBinder*))
      let stTy ← d.app `State
      let xs ← cl.mapM fun _ => fresh
      let prodT ← prodTy (cl.map (·.type))
      let prodP ← prodVal (xs.map fun x => (x : Term))
      let patS ← `(⟨$xs,*⟩)
      emit (← `(command|
        def $(mkIdent (d.N ++ `StateEquiv)) $paramBinders* : $stTy ≃ $prodT where
          toFun | $patS => $prodP
          invFun | $prodP => $patS
          left_inv | $patS => rfl
          right_inv | $prodP => rfl))
      emit (← `(command|
        @[instance] theorem $(mkIdent (d.N ++ `instCanHoldState)) $(d.binders)* :
            ACLang.CanHold $(d.M) $stTy :=
          ACLang.CanHold.ofEquiv (Equiv.symm $(← d.app `StateEquiv))))
      pure (.struct stTy)
    else
      emit (← `(command|
        @[reducible] def $(mkIdent (d.N ++ `State)) $paramBinders* : Type :=
          $(← prodTy (cl.map (·.type)))))
      pure (.tuple (← d.app `State))
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (d.N ++ `QState)) $(d.binders)* : $(d.M) :=
      $(← qTensor d.M (qFields.map (·.obj)))))
  return (stateFmt, ← d.app `QState)

/-- `N.init`: the initial state preparation as `HProg QIface.empty (𝟙_ M) N.Q N.State`. -/
def DeclCtx.emitInitQ (d : DeclCtx) (qfs : Array (Field × Bool)) (env : QEnv) (QObj : Term) :
    CommandElabM Term := do
  let stTy ← env.stateTy
  let initTy ← `(ACLang.HProg (ACLang.QIface.empty (C := $(d.M)))
    (CategoryTheory.MonoidalCategoryStruct.tensorUnit $(d.M)) $QObj $stTy)
  d.emitBody `init initTy (← genInitQ env qfs 0 #[])
  `(CategoryTheory.MonoidalCategoryStruct.tensorObj (AC.reg $(d.M) $stTy) $QObj)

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

/-- **Elaborate a resource that holds quantum data**: its faces hybrid, compiled to one flat
`N.hsys : ACLang.HSystem QIface.empty N.O`. With `facesOf := B`, reuses `B`'s faces and `B.State`. -/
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
  let (stateFmt, QObj) ← d.emitStateQ params cl qFields facesOf
  let env0 : QEnv := { M, params, Γ := #[], qFields, clFields := cl, stateFmt }
  let S ← d.emitInitQ qfs env0 QObj
  let IEmpty ← `(ACLang.QIface.empty (C := $M))
  -- the rules: tried in order, a guarded one falling through to the next
  let mut alts : Array (TSyntax ``matchAlt) := #[]
  let mut eqs : Array (Name × Term × Term) := #[]
  for h : fi in [0:faces.size] do
    let f := faces[fi]
    for q in f.questions do
      let rs := it.rules.filter fun r => r.face == f.name && r.tag == q.tag
      let (pay, ans) := (← shapeOf M params q.payload, ← shapeOf M params q.answer)
      let env := { env0 with answer := ans }
      let (rs, covered) ← rulesFor f.name rs q
      let (hty, hfn) ← withRef q.ref <| handlerQ env pay IEmpty QObj fun v => do
        let last ← if covered then pure none
          else some <$> genReplyCore { env with Γ := qFields } q.ref (← `(())) #[]
        rs.foldrM (init := last) (fun r next => do
          let (c, qn) ← pay.split r.pat r.ref
          let body ← `(let $c:term := $v; $(← genQ { env with Γ := bindQ pay qn qFields } r.body.toList none))
          match r.guard, next with
          | some g, some next => `(if $g then $body else $next)
          | _, _ => pure body) <&> (·.get!)
      let hn := Name.mkSimple s!"handle_{f.name}_{q.tag}"
      d.emitBody hn hty hfn
      let port ← resourcePort it.honest.size fi f q
      eqs := eqs.push (Name.mkSimple s!"step_{f.name}_{q.tag}", port, ← d.app hn)
      alts := alts.push (← `(matchAltExpr| | $port => $(← d.app hn)))
  if alts.isEmpty then
    alts := alts.push (← `(matchAltExpr| | j => nomatch j))
  let stTy ← env0.stateTy
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (d.N ++ `hsys)) $(d.binders)* :
        ACLang.HSystem (ACLang.QIface.empty (C := $M)) ($O) where
      S := $stTy
      canS := inferInstance
      Q := $QObj
      init := $(← d.app `init)
      handle := fun j => match j with $alts:matchAlt*))
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (d.N ++ `res)) $(d.binders)* : AC.Resource (C := $M) ($O).iface :=
      ($(← d.app `hsys)).res))
  emit (← `(command| theorem $(mkIdent (d.N ++ `State_eq)) $(d.binders)* : ($(← d.app `res)).State = $S := rfl))
  for (nm, port, _) in eqs do
    emit (← `(command|
      theorem $(mkIdent (d.N ++ nm)) $(d.binders)* :
        ($(← d.app `res)).step $port = ($(← d.app `hsys)).stepM $port := rfl))
  d.emitSystem `ACLang.QIface H E stx (reducible := true)
  modifyEnv (quantumExt.addEntry · (d.ns ++ d.N, ()))

/-! ## Converters -/

/-- **Generate a converter that holds quantum data**, or sits on hybrid faces:
ALWAYS emits a flat `N.hsys : ACLang.HSystem I_q O_q` (whether single-face or multi-face), and
defines `N : AC.Converter I O` from it via `HSystem.conv` or `HSystem.convOn`. -/
def genConvQ (N : Name) (inner outer : View) (fields : Array Field) (handlers : Array Handler)
    (ref : Syntax) (params : Array Syntax) (fill : Bool) (helpers : Array Syntax := #[]) : CommandElabM Unit := do
  let M ← model
  let (I, O) := (← inner.core, ← outer.core)
  let (Iq, Oq) := (← inner.qiface M, ← outer.qiface M)
  let (answered, missing) ← matchHandlers outer handlers fill ref
  let (qfs, cl, qFields) ← splitFields M params fields
  let shapes (l : Leaf) : CommandElabM (Shape × Shape) :=
    return (← shapeOf M params l.q.payload, ← shapeOf M params l.q.answer)
  let d ← declCtx N params (cl.map (·.type) ++
    (← heldQ M params (((← inner.leaves) ++ (← outer.leaves)).map (·.q)))) ref
  let (stateFmt, QObj) ← d.emitStateQ params cl qFields
  let env0 : QEnv := { M, params, Γ := #[], qFields, clFields := cl, stateFmt }
  let S ← d.emitInitQ qfs env0 QObj
  let mut helperDefs : Array (Name × Term) := #[]
  for hlp in helpers do
    let hn := hlp[1]!.getId
    let body := bodyStmts hlp[3]!
    if endsInReply body then throwErrorAt hlp "a helper cannot reply"
    let ask (addr : Syntax) : CommandElabM (Option Ask) := do
      let some l' ← inner.resolve addr addr.getId.components none | return none
      let (p, a) ← shapes l'
      return some { port := l'.port, payload := p, answer := a }
    let envH := { env0 with Γ := qFields, ask? := some ask, helpers := helperDefs }
    let stTy ← env0.stateTy
    let stPat ← env0.statePat
    let hty ← `($stTy → ACLang.HProg $Iq $QObj $QObj $stTy)
    let hbody ← withRef hlp <| genQ envH body.toList (rejoin envH hlp "a helper" fun envB => do
      `(ACLang.HProg.pure $(← envB.packState)))
    let hfn ← `(fun ($stPat:term : $stTy) => $hbody)
    d.emitBody hn hty hfn
    helperDefs := helperDefs.push (hn, ← d.app hn)
  let env0 := { env0 with helpers := helperDefs }
  let mut halts : Array (TSyntax ``matchAlt) := #[]
  let mut eqs : Array (Name × Term) := #[]
  for (l, h) in answered do
    let ask (addr : Syntax) : CommandElabM (Option Ask) := do
      let some l' ← inner.resolve addr addr.getId.components h.party | return none
      let (p, a) ← shapes l'
      return some { port := l'.port, payload := p, answer := a }
    let (pay, ans) ← shapes l
    let env := { env0 with answer := ans, ask? := some ask }
    let body := bodyStmts h.stx[4]!
    let (hty, hfn) ← withRef h.stx <| handlerQ env pay Iq QObj fun v => do
      let (c, qn) ← pay.split (optArg h.stx[2]!) h.stx
      `(let $c:term := $v; $(← genQ { env with Γ := bindQ pay qn qFields } body.toList none))
    let hn := Name.mkSimple ("handle_" ++ "_".intercalate (l.path.map toString))
    d.emitBody hn hty hfn
    eqs := eqs.push (Name.mkSimple ("answer_" ++ "_".intercalate (l.path.map toString)), l.port)
    halts := halts.push (← `(matchAltExpr| | $(l.port) => $(← d.app hn)))
  -- `skip`: answered with the answer type's `default`
  for l in missing do
    let (pay, ans) ← shapes l
    unless pay.isClassical && ans.isClassical do
      throwErrorAt ref "`{l.path}` carries quantum data, so a handler answers it"
    let env := { env0 with answer := ans, Γ := qFields }
    let (_, hfn) ← handlerQ env pay Iq QObj fun _ => do genReplyCore env ref (← `(default)) #[]
    halts := halts.push (← `(matchAltExpr| | $(l.port) => $hfn))
  if halts.isEmpty then halts := halts.push (← `(matchAltExpr| | j => nomatch j))
  let stTy ← env0.stateTy
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (N ++ `hsys)) $(d.binders)* :
        ACLang.HSystem $Iq $Oq where
      S := $stTy
      canS := inferInstance
      Q := $QObj
      init := $(← d.app `init)
      handle := fun j => match j with $halts:matchAlt*))
  if inner.isSingleFace && outer.isSingleFace then
    emit (← `(command|
      @[reducible] noncomputable def $(mkIdent N) $(d.binders)* : AC.Converter (C := $M) $I $O :=
        ($(← d.app `hsys)).conv))
  else
    let mI ← relabelId I (← `(($Iq).iface))
    let mJ ← relabelId (← `(($Oq).iface)) O
    emit (← `(command|
      @[reducible] noncomputable def $(mkIdent N) $(d.binders)* : AC.Converter (C := $M) $I $O :=
        ($(← d.app `hsys)).convOn $mI $mJ))
  emit (← `(command|
    theorem $(mkIdent (N ++ `State_eq)) $(d.binders)* : ($(← refTo (d.ns ++ d.N) d.args)).State = $S := rfl))
  for (nm, port) in eqs do
    if inner.isSingleFace && outer.isSingleFace then
      emit (← `(command|
        theorem $(mkIdent (N ++ nm)) $(d.binders)* :
          ($(← refTo (d.ns ++ d.N) d.args)).answer $port = ($(← d.app `hsys)).answer $port := rfl))

end ACLang.Elab
