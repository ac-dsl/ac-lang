/-
# Declarations: what every generator shares

A generated declaration `N` takes the declaration's parameters and the instance arguments read off what
it holds (`DeclCtx`), and refers to what it generates by root-qualified name: inside `def N`, a bare
`N.res` would be a field of `N`.

A resource, classical or quantum, is generated alike around its answers: its faces' tags, `N.H` and
`N.O` (the honest faces, then all, `E` last), and the system `N`, its resource behind the relay from
the faces side by side to the core's sum. Its kind of face (`CIface` or `QIface`) is all that differs.
A classical declaration's state, preparation and port alternatives are generated here too.
-/
import ACLang.Elab.Stmt
import ACLang.Elab.Emit

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- What a generated declaration is made with: the model, its name, parameters and binders, and the
arguments a reference to what it generates applies. -/
structure DeclCtx where
  /-- The model. -/
  M : Term
  /-- The declaration's name. -/
  N : Name
  /-- Its parameters, as binders. -/
  binders : Array (TSyntax ``bracketedBinder)
  /-- The arguments a reference to what it generates applies. -/
  args : Array Term
  /-- Its namespace. -/
  ns : Name

/-- The declaration `N`, its parameters, and the instance arguments the types it holds need. -/
def declCtx (N : Name) (params : Array Syntax) (held : Array Term) (ref : Syntax) : CommandElabM DeclCtx := do
  let M ← model
  return { M, N, binders := params.map (⟨·⟩) ++ (← instBinders M params held ref),
           args := (binderNames params).map fun n => mkIdent n, ns := ← getCurrNamespace }

/-- A reference to `N.n`, generated. -/
def DeclCtx.app (d : DeclCtx) (n : Name) : CommandElabM Term := refTo (d.ns ++ d.N ++ n) d.args

/-! ## Faces -/

/-- `N.F.Tag`, the questions of face `F`; and a function on them, from each question's value. -/
def emitTags (N : Name) (f : Face) : CommandElabM ((Question → CommandElabM Term) → CommandElabM Term) := do
  let ctors ← f.questions.mapM fun q => `(Lean.Parser.Command.ctor| | $(mkIdent q.tag):ident)
  emit (← `(command| inductive $(mkIdent (N ++ f.name ++ `Tag)) where $ctors:ctor* deriving DecidableEq))
  return fun rhs => do
    if f.questions.isEmpty then return ← `(fun i => nomatch i)
    `(fun $(← f.questions.mapM fun q => do `(matchAltExpr| | .$(mkIdent q.tag):ident => $(← rhs q))):matchAlt*)

/-- `N.F.Tag` and `N.F : CIface M`. -/
def genFace (N : Name) (M : Term) (binders : Array (TSyntax ``bracketedBinder)) (f : Face) :
    CommandElabM Unit := do
  let alt ← emitTags N f
  let inst (t : Option Term) : CommandElabM Term := do
    `(inferInstanceAs (ACLang.CanHold $M $(← payloadType t)))
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (N ++ f.name)) $binders* : ACLang.CIface $M where
      Port := $(mkIdent (N ++ f.name ++ `Tag))
      Q := $(← alt (payloadType ·.payload))
      A := $(← alt (payloadType ·.answer))
      canQ := $(← alt (inst ·.payload))
      canA := $(← alt (inst ·.answer))))

/-- `N.F`, the face `F` of the resource `B` it is declared from (`resource N := B with …`): the same
ports, so that `N` and `B` are compared, and assumed apart, on one interface. `K` is the faces' kind,
`ACLang.CIface` or `ACLang.QIface`. -/
def aliasFace (d : DeclCtx) (B : Name) (f : Face) (K : Name := `ACLang.CIface) : CommandElabM Unit := do
  emit (← `(command|
    @[reducible] noncomputable def $(mkIdent (d.N ++ f.name)) $(d.binders)* : $(mkIdent K) $(d.M) :=
      $(← refTo (B ++ f.name) d.args)))

/-! ## Resources -/

/-- A resource's `N.H` and `N.O`, of faces of the kind `K` (`ACLang.CIface` or `ACLang.QIface`):
`H`, `E` and `O`, as references. -/
def DeclCtx.emitFaces (d : DeclCtx) (K : Name) (honest : Array Face) : CommandElabM (Term × Term × Term) := do
  let (sum, ty) := (mkIdent (K ++ `sum), mkIdent K)
  let H ← nestR (← honest.mapM (d.app ·.name)) (fun a b => `($sum $a $b)) (mkIdent (K ++ `empty))
  emit (← `(command| @[reducible] noncomputable def $(mkIdent (d.N ++ `H)) $(d.binders)* : $ty $(d.M) := $H))
  let (H, E) := (← d.app `H, ← d.app `E)
  emit (← `(command| @[reducible] noncomputable def $(mkIdent (d.N ++ `O)) $(d.binders)* : $ty $(d.M) :=
    $sum $H $E))
  return (H, E, ← d.app `O)

/-- The resource's system `N`: `N.res`, read on the core's sum of its faces, port by port. Reducible when
asked (hybrid resources, whose `N.res` is reducible too: `ACLang.Quantum.Elab.Decl`), sealed otherwise. -/
def DeclCtx.emitSystem (d : DeclCtx) (K : Name) (H E : Term) (stx : Syntax) (reducible := false) :
    CommandElabM Unit := do
  emit (← `(command|
    noncomputable def $(mkIdent d.N) $(d.binders)* :
        AC.Converter (AC.Interface.empty (C := $(d.M))) (($H).iface ⊕ᵢ ($E).iface) :=
      ($(mkIdent (K ++ `unsum)) $(← d.app `res)).toConv))
  if reducible then emit (← `(command| attribute [reducible] $(mkIdent d.N)))
  modifyEnv (resourceExt.addEntry · (d.ns ++ d.N, stx))
  modifyEnv (resBindersExt.addEntry · (d.ns ++ d.N, d.binders.map (·.raw)))

/-- The port of question `q` of a resource's `fi`-th face, `E` last. -/
def resourcePort (nHonest fi : Nat) (f : Face) (q : Question) : CommandElabM Term := do
  if f.name == `E then return ← `(Sum.inr .$(mkIdent q.tag):ident)
  `(Sum.inl $(← injTerm nHonest fi (← `(.$(mkIdent q.tag):ident))))

/-! ## Rules -/

/-- A question's rules, checked: each replies, with the question's answer; those up to the first
without a guard, which answers in every state. Without one, the question must have a bare answer,
given when no rule matches (**S13**). -/
def rulesFor (face : Name) (rules : Array Rule) (q : Question) : CommandElabM (Array Rule × Bool) := do
  for r in rules do
    unless endsInReply r.body do throwErrorAt r.ref "a rule's body ends with `reply`"
    for rp in r.body.flatMap (collectKind ``AcSpec.sReply) do
      unless splitDotted rp[1]!.getId == some (face, q.reply) do
        throwErrorAt rp[1]! "this question is answered with `{face}.{q.reply}`"
  if let some i := rules.findIdx? (·.guard.isNone) then return (rules.extract 0 (i + 1), true)
  if q.answer.isSome then
    throwErrorAt q.ref "S13: the answer to `{q.tag}` carries data, so some rule must answer it in \
      every state; give its last rule no `requires`"
  return (rules, false)

/-! ## Classical state -/

/-- A classical declaration's state: its fields' register types, the fields as locals, and the state
as the tuple of the fields. -/
structure CState where
  /-- The fields' register types, as a list. -/
  Ts : Term
  /-- The fields, as locals. -/
  vars : Array Ident
  /-- The state, as the tuple of the fields. -/
  state : Term

/-- The classical state of the fields `fields`. -/
def cState (M : Term) (fields : Array Field) : CommandElabM CState := do
  let regTys ← fields.mapM fun f => `(ACLang.RegTy.of (C := $M) $(f.type))
  return { Ts := ← `([$regTys,*]), vars := fields.foldl (fun acc f => acc ++ patVars f.pat) #[],
           state := ← tupleOf (fields.map (·.pat)) }

/-- `N.init`: the fields prepared, given or drawn, as classical code. -/
def DeclCtx.emitInitC (d : DeclCtx) (fields : Array Field) (st : CState) : CommandElabM Unit := do
  let mut items : Array (TSyntax `doElem) := #[]
  for f in fields do
    if f.draw then
      items := items.push (← `(doElem| let $(f.pat):term ← ($(← drawOf f.init) : ACLang.Eff _ $(f.type))))
    else items := items ++ (← letTyped f.pat f.type f.init)
  let seq ← mkSeq (items.push (← `(doElem| pure $(st.state))))
  emit (← `(command|
    noncomputable def $(mkIdent (d.N ++ `init)) $(d.binders)* :
        ACLang.Eff (ACLang.CIface.empty (C := $(d.M))) (ACLang.Vals ($(st.Ts) : List (ACLang.RegTy $(d.M)))) := do
      $seq:doSeq))

/-- A classical handler's alternative at `port`: the question bound to `x`, the state's values read
with their declared types, the fields as mutable locals, then `body`. The block's type is spelled out,
so that its body is typed concretely. -/
def altC (fields : Array Field) (st : CState) (port : Term) (x : Ident) (answer : Option Term)
    (body : Array (TSyntax `doElem)) : CommandElabM (TSyntax ``matchAlt) := do
  let vs ← fields.mapM fun _ => fresh
  let reads ← (fields.zip vs).foldlM (init := #[]) fun acc (f, v) => do
    return acc ++ (← letTyped f.pat f.type v)
  let mutLets ← st.vars.mapM fun v => `(doElem| let mut $v:ident := $v)
  let ty ← `($(← payloadType answer) × $(← fields.foldrM (fun f b => `($(f.type) × $b)) (← `(PUnit))))
  let seq ← mkSeq (reads ++ mutLets ++ body)
  `(matchAltExpr| | $port, $x, $(← tupleOf vs) => show ACLang.Eff _ $ty from do $seq:doSeq)

end ACLang.Elab
