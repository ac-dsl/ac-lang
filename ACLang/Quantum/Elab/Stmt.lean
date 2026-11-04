/-
# Bodies that hold quantum data

A declaration that holds quantum data — a state field, or a question or an answer carrying an object
of the model — compiles each body to a program of the core, written with the context combinators
(`ACLang.Target.Context`). Two kinds of data are kept apart:

* **classical data is Lean.** The state's classical fields are looked at on entry (`readAll`) and
  written back at `reply` (`writeAll`); a classical answer or measurement outcome is looked at as it
  arrives (`caseAt`). `let`, `when`, `for` are Lean's own;
* **quantum data is in the context.** The elaborator tracks which quantum values the program holds,
  in order, and writes every rearrangement. A quantum value is used once: an operation consumes its
  inputs, a reply what it answers with. Nothing is discarded unless the specification says `drop`, and
  no classical expression reads quantum data.

**Operations are Lean terms.** `x <- op a q` applies the morphism `op a` to the quantum values `q`
among the arguments, in order. Its result is classical exactly when the morphism lands in a register:
a measurement. One that takes no quantum value is a preparation.

The state of such a declaration is `ctx (regs Ts ++ Q)`: its classical fields' registers, then its
quantum fields. A question at a hybrid port is `ctx (reg Q :: QIn)`, at a classical one `reg Q`.
-/
import ACLang.Elab.Emit
import ACLang.Quantum.Hybrid

namespace ACLang.Elab

open Lean Elab Command Meta Lean.Parser.Term

/-! ## Quantum or classical -/

/-- Elaborate under the declaration's parameters, and the section's variables. -/
def underParams {α : Type} (params : Array Syntax) (k : TermElabM α) : CommandElabM α :=
  runTermElabM fun _ => Term.withoutErrToSorry <| Term.elabBinders params fun _ => k

/-- **Is `t` quantum?** A type is classical data; an object of the model `M`, quantum data. -/
def isQuantumType (M : Term) (params : Array Syntax) (t : Term) : CommandElabM Bool :=
  underParams params do
    let e ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← whnf (← inferType e)
    if ty.isSort then return false
    if ← isDefEq ty (← Term.elabTerm M none) then return true
    throwErrorAt t "`{t}` is neither a type (classical data) nor an object of the model `{M}` \
      (quantum data)"

/-- Does the morphism a Lean term denotes land in a register — is it a measurement? -/
def landsInRegister (params : Array Syntax) (head : Syntax) : CommandElabM Bool := underParams params do
  let e ← Term.elabTerm head none
  Term.synthesizeSyntheticMVarsNoPostponing
  forallTelescope (← instantiateMVars (← inferType e)) fun _ body => do
    let body ← if body.isAppOfArity ``Quiver.Hom 4 then pure body else whnfR body
    unless body.isAppOfArity ``Quiver.Hom 4 do
      throwErrorAt head "`{head}` is not an operation of the model: an operation is a Lean function, \
        of classical arguments, to a morphism `A ⟶ B` — a preparation, a channel, or a measurement \
        (`A ⟶ reg _ X`)"
    let B := body.getArg! 3
    return B.isAppOf ``AC.reg || B.isAppOf ``AC.Register.obj

/-! ## Shapes -/

/-- A component of a payload or an answer: classical, of a Lean type, or quantum, an object. -/
inductive QPart where
  | cl (ty : Term)
  | qu (obj : Term)
deriving Inhabited

/-- What a payload or an answer is made of, in order. -/
structure Shape where
  /-- The components, in order. -/
  parts : Array QPart := #[]
deriving Inhabited

/-- `A₁ × … × Aₙ`, or `Unit`. -/
def prodTy (ts : Array Term) : CommandElabM Term := do
  nestR ts (fun a b => `($a × $b)) (← `(Unit))

/-- `(a₁, …, aₙ)`, or `()`. -/
def prodVal (vs : Array Term) : CommandElabM Term := do
  nestR vs (fun a b => `(($a, $b))) (← `(()))

namespace Shape

/-- The classical components. -/
def cls (s : Shape) : Array Term := s.parts.filterMap fun | .cl t => some t | _ => none
/-- The quantum components. -/
def qus (s : Shape) : Array Term := s.parts.filterMap fun | .qu o => some o | _ => none
/-- The classical components, as one type, `Unit` when there are none. -/
def clTy (s : Shape) : CommandElabM Term := prodTy s.cls
/-- Whether the shape holds no quantum data. -/
def isClassical (s : Shape) : Bool := s.qus.isEmpty

end Shape

/-- The components of `A × B × C`, as written: a product is split before anything is elaborated, for
an object of the model may coerce to a type. -/
partial def prodParts (t : Syntax) : Array Syntax :=
  if t.isOfKind ``paren then prodParts t[1]! else go t
where
  /-- The components of a right-nested product. -/
  go (t : Syntax) : Array Syntax := if t.getKind == `«term_×_» then #[t[0]!] ++ go t[2]! else #[t]

/-- The shape of a payload or an answer type. -/
def shapeOf (M : Term) (params : Array Syntax) (t? : Option Term) : CommandElabM Shape := do
  let some t := t? | return {}
  let comps := prodParts t
  let qs ← comps.mapM fun c => isQuantumType M params ⟨c⟩
  if !qs.any id then return { parts := #[.cl t] }
  return { parts := (comps.zip qs).map fun (c, q) => if q then .qu ⟨c⟩ else .cl ⟨c⟩ }

/-- The elements of a tuple `(a, b, c)`. -/
def tupleElems (s : Syntax) : Option (Array Syntax) :=
  if s.isOfKind ``tuple then
    let inner := s[1]!
    if inner.getNumArgs == 0 then some #[] else some (#[inner[0]!] ++ inner[2]!.getSepArgs)
  else none

/-- A value or a pattern, split by a shape: its classical part, as one term, and its quantum
components. -/
def Shape.split (sh : Shape) (v? : Option Syntax) (ref : Syntax) :
    CommandElabM (Term × Array Syntax) := do
  if sh.parts.isEmpty then return (← `(()), #[])
  let some v := v? | throwErrorAt ref "this carries a value: name it"
  if sh.isClassical then return (⟨v⟩, #[])
  if sh.parts.size == 1 then return (← `(()), #[v])
  let some es := tupleElems v
    | throwErrorAt v "this carries {sh.parts.size} components, classical and quantum: write them as a tuple"
  unless es.size == sh.parts.size do
    throwErrorAt v "this carries {sh.parts.size} components, here {es.size}"
  let mut cls : Array Term := #[]
  let mut qus : Array Syntax := #[]
  for (p, e) in sh.parts.zip es do
    match p with
    | .cl _ => cls := cls.push ⟨e⟩
    | .qu _ => qus := qus.push e
  return (← prodVal cls, qus)

/-! ## Where a body is generated -/

/-- A quantum value held: its name, and its object. -/
structure QVar where
  /-- The value's name. -/
  name : Name
  /-- Its object. -/
  obj : Term
deriving Inhabited

/-- A question asked inside: its port, whether it is hybrid, and its shapes. -/
structure Ask where
  /-- The port asked. -/
  port : Term
  /-- Whether its face carries quantum data. -/
  hybrid : Bool
  /-- The shape of the question's payload. -/
  payload : Shape
  /-- The shape of its answer. -/
  answer : Shape

/-- Where a body is generated. -/
structure QEnv where
  /-- The model. -/
  M : Term
  /-- The declaration's parameters. -/
  params : Array Syntax
  /-- The quantum values held, in order. -/
  Γ : Array QVar
  /-- The quantum fields, as declared. -/
  qFields : Array QVar
  /-- The classical fields, as declared: Lean locals, read on entry. -/
  clFields : Array Field
  /-- What the dominating guards established (**S9**). -/
  facts : Facts := []
  /-- The answer being produced, and whether its port is hybrid. -/
  answer : Shape
  /-- Whether the answer's port is hybrid. -/
  hybridOut : Bool
  /-- In a converter: the inside, and its questions by name. -/
  inner? : Option Term := none
  /-- Reads a question asked inside, when the syntax is one. -/
  ask? : Option (Syntax → CommandElabM (Option Ask)) := none

namespace QEnv

/-- The objects of the quantum values held. -/
def objs (e : QEnv) : Array Term := e.Γ.map (·.obj)
/-- Their names. -/
def names (e : QEnv) : Array Name := e.Γ.map (·.name)
/-- Whether the quantum value `n` is held. -/
def has (e : QEnv) (n : Name) : Bool := e.Γ.any (·.name == n)
/-- Whether `n` is a quantum field. -/
def isQField (e : QEnv) (n : Name) : Bool := e.qFields.any (·.name == n)
/-- Whether `n` is a classical field. -/
def isClField (e : QEnv) (n : Name) : Bool :=
  e.clFields.any fun f => (patVars f.pat).any (·.getId == n)
/-- The facts that still hold once the names `p` binds are bound anew. -/
def rebind (e : QEnv) (p : Syntax) : Facts := (patVars p).foldl (fun f v => f.forget v.getId) e.facts
/-- The quantum value at `i`, renamed `n`. -/
def rename (e : QEnv) (i : Nat) (n : Name) : QEnv := { e with Γ := e.Γ.set! i { e.Γ[i]! with name := n } }

end QEnv

/-- A list of objects. -/
def listOf (T : Term) (ts : Array Term) : CommandElabM Term :=
  if ts.isEmpty then `(([] : List $T)) else `([$ts,*])

/-- The classical fields' register types. -/
def regTysOf (M : Term) (fs : Array Field) : CommandElabM Term := do
  listOf (← `(ACLang.RegTy $M)) (← fs.mapM fun f => `(ACLang.RegTy.of (C := $M) $(f.type)))

/-- The registers of the classical fields, then the quantum fields: the state's objects. -/
def stateList (env : QEnv) : CommandElabM Term := do
  `(ACLang.regs $(← regTysOf env.M env.clFields) ++ $(← listOf env.M (env.qFields.map (·.obj))))

/-- Every identifier in a piece of syntax. -/
partial def idents (s : Syntax) : Array Name :=
  if s.isIdent then #[s.getId] else s.getArgs.foldl (fun acc a => acc ++ idents a) #[]

/-- A classical expression must not read quantum data. -/
def checkClassical (env : QEnv) (e : Syntax) : CommandElabM Unit := do
  for n in idents e do
    if env.has n || env.isQField n then
      throwErrorAt e "`{n}` is quantum data, and a classical expression would copy it: measure it, \
        or pass it to an operation"

/-- Morphisms in sequence. -/
def compAll (ms : Array Term) : CommandElabM Term := do
  let some m := ms[0]? | `(CategoryTheory.CategoryStruct.id _)
  ms[1:].foldlM (fun a b => `(CategoryTheory.CategoryStruct.comp $a $b)) m

/-- Morphisms in sequence, then the program `k`. -/
def precompAll (ms : Array Term) (k : Term) : CommandElabM Term := do
  if ms.isEmpty then return k
  `(AC.Prog.precomp $(← compAll ms) $k)

/-- Rearrange the context into the order `target`: each, from the last, brought to the front. -/
def arrangeTo (M : Term) (Γ : Array QVar) (target : Array Name) : CommandElabM (Array Term × Array QVar) := do
  let mut Γ := Γ
  let mut ms : Array Term := #[]
  let mut keep := 0
  while keep < target.size && keep < Γ.size &&
      Γ[Γ.size - 1 - keep]!.name == target[target.size - 1 - keep]! do
    keep := keep + 1
  for n in (target[:target.size - keep].toArray).reverse do
    let some i := Γ.findIdx? (·.name == n) | throwError "internal: `{n}` is not held"
    if i != 0 then
      let (Γ₁, A, Γ₂) := (Γ[:i].toArray, Γ[i]!, Γ[i+1:].toArray)
      ms := ms.push (← `((ACLang.toFront $(← listOf M (Γ₁.map (·.obj))) $(A.obj)
        $(← listOf M (Γ₂.map (·.obj)))).hom))
      Γ := #[A] ++ Γ₁ ++ Γ₂
  return (ms, Γ)

/-- The quantum values a list of names names, each held, none twice. -/
def quantumNames (env : QEnv) (qs : Array Syntax) : CommandElabM (Array Name) := do
  let mut out : Array Name := #[]
  for q in qs do
    unless q.isIdent do throwErrorAt q "quantum data is passed by name: bind it first"
    let n := q.getId
    unless env.has n do
      throwErrorAt q "`{n}` is not quantum data held here, or it has been used already: quantum data \
        is not copied"
    if out.contains n then throwErrorAt q "`{n}` is used twice: quantum data is not copied"
    out := out.push n
  return out

/-- Names for quantum values just bound: fresh, and not fields. -/
def bindNames (env : QEnv) (qs : Array Syntax) : CommandElabM (Array Name) :=
  qs.mapM fun q => do
    unless q.isIdent do throwErrorAt q "quantum data is bound to a name"
    if env.has q.getId || env.isQField q.getId || env.isClField q.getId then
      throwErrorAt q "`{q.getId}` already names data here"
    return q.getId

/-! ## Bodies -/

/-- `reply` with the classical value `u` and the quantum values `qs`: put the quantum fields back
after the answer's quantum parts, write the classical fields, prepare the answer's register. -/
def genReplyCore (env : QEnv) (ref : Syntax) (u : Term) (qs : Array Name) : CommandElabM Term := do
  let target := qs ++ env.qFields.map (·.name)
  for v in env.Γ do
    unless target.contains v.name do
      throwErrorAt ref "the quantum value `{v.name}` would be discarded here: reply with it, store it \
        in a quantum field, or `drop` it"
  for f in env.qFields do
    unless env.has f.name do
      throwErrorAt ref "the quantum field `{f.name}` has been used, and is given no new value before \
        this `reply`"
  let (perm, Γ') ← arrangeTo env.M env.Γ target
  let qa ← listOf env.M ((Γ'[:qs.size].toArray).map (·.obj))
  let qf ← listOf env.M (env.qFields.map (·.obj))
  let Ts ← regTysOf env.M env.clFields
  let U ← env.answer.clTy
  let st ← stateList env
  let mut ms := perm.push (← `(ACLang.writeAll $qa $qf $Ts $(← tupleOf (env.clFields.map (·.pat)))))
  ms := ms.push (← `(ACLang.intro [] ($qa ++ $st) (AC.Register.point (C := $(env.M)) ($u : $U))))
  if env.hybridOut then
    ms := ms.push (← `((ACLang.appendIso (AC.reg $(env.M) $U :: $qa) $st).hom))
  `(AC.Prog.ret $(← compAll ms))

mutual

/-- **A body, as a program.** `k?` is what follows a body that does not reply. -/
partial def genQ (env : QEnv) (ss : List Syntax) (k? : Option (QEnv → CommandElabM Term)) :
    CommandElabM Term := do
  match ss with
  | [] => match k? with
    | some k => k env
    | none => throwError "a body ends with `reply`"
  | s :: rest =>
    match s.getKind with
    | ``AcSpec.sReply =>
      unless rest.isEmpty do throwErrorAt rest.head! "`reply` ends a body"
      let (u, qs) ← env.answer.split (optArg s[2]!) s
      checkClassical env u
      genReplyCore env s (env.facts.rw u) (← quantumNames env qs)
    | ``AcSpec.sLet =>
      let rhs := s[3]!
      -- `let w := q`, `q` quantum: a move
      if rhs.isIdent && env.has rhs.getId then
        let some i := env.Γ.findIdx? (·.name == rhs.getId) | throwError "internal"
        let #[m] ← bindNames env #[s[1]!] | throwError "internal"
        return ← genQ (env.rename i m) rest k?
      checkClassical env rhs
      `(let $(⟨s[1]!⟩):term := $(env.facts.rw ⟨rhs⟩); $(← genQ env rest k?))
    | ``AcSpec.sAssign =>
      let x : Ident := ⟨s[0]!⟩
      if env.isQField x.getId then
        if env.has x.getId then
          throwErrorAt x "`{x.getId}` still holds quantum data, which this would discard: `drop` it first"
        let e := s[2]!
        let some i := if e.isIdent then env.Γ.findIdx? (·.name == e.getId) else none
          | throwErrorAt e "a quantum field is given quantum data held here, by name"
        return ← genQ (env.rename i x.getId) rest k?
      unless env.isClField x.getId do throwErrorAt x "`{x.getId}` is not a state field"
      checkClassical env s[2]!
      `(let $x:ident := $(env.facts.rw ⟨s[2]!⟩);
        $(← genQ { env with facts := env.facts.forget x.getId } rest k?))
    | ``AcSpec.sSample =>
      let d := s[2]!
      unless d.isOfKind ``AcSpec.uniformStx do
        throwErrorAt d "here a draw is uniform, `uniform T`: a declaration holding quantum data runs \
          other distributions as operations"
      checkClassical env s[0]!
      `(ACLang.sampleAt $(⟨d[1]!⟩) $(← listOf env.M env.objs) fun $(⟨s[0]!⟩):term =>
          $(← genQ { env with facts := env.rebind s[0]! } rest k?))
    | ``AcSpec.sBind =>
      if (optGroup s[3]!).isSome then throwErrorAt s "`using` runs classical code"
      if let some (a, arg) ← askOf env s[2]! then return ← genCall env s a arg (some s[0]!) rest k?
      genOp env s[0]! s[2]! rest k?
    | ``AcSpec.sCall =>
      let some ask := env.ask? | throwErrorAt s "a resource asks nothing: questions are asked by converters"
      let some a ← ask s[0]! | throwErrorAt s[0]! "no question `{s[0]!.getId}` inside"
      genCall env s a (optArg s[1]!) none rest k?
    | ``AcSpec.sDrop =>
      let n := s[1]!.getId
      let some i := env.Γ.findIdx? (·.name == n) | throwErrorAt s[1]! "`{n}` is not quantum data held here"
      let (Γ₁, Γ₂) := (env.Γ[:i].toArray, env.Γ[i+1:].toArray)
      let m ← `(ACLang.dropAt $(← listOf env.M (Γ₁.map (·.obj))) $(← listOf env.M (Γ₂.map (·.obj))) $(env.Γ[i]!.obj))
      precompAll #[m] (← genQ { env with Γ := Γ₁ ++ Γ₂ } rest k?)
    | ``AcSpec.sWhen => genWhenQ env s rest k?
    | ``AcSpec.sFor => genForQ env s rest k?
    | _ => throwErrorAt s "unsupported statement"

/-- `c.Q`, or `c.Q a`: a question asked inside, if the converter has one by that name. -/
partial def askOf (env : QEnv) (e : Syntax) : CommandElabM (Option (Ask × Option Syntax)) := do
  let some ask := env.ask? | return none
  if e.isIdent then return (← ask e).map (·, none)
  if e.isOfKind ``app && e[0]!.isIdent && e[1]!.getNumArgs == 1 then
    return (← ask e[0]!).map (·, some (e[1]!)[0]!)
  return none

/-- Ask the question `a` inside: `x <- c.Q arg`, or `c.Q arg`. -/
partial def genCall (env : QEnv) (ref : Syntax) (a : Ask) (arg? : Option Syntax) (lhs? : Option Syntax)
    (rest : List Syntax) (k? : Option (QEnv → CommandElabM Term)) : CommandElabM Term := do
  let some inner := env.inner? | throwErrorAt ref "internal: a question outside a converter"
  let (q, qs) ← a.payload.split arg? ref
  checkClassical env q
  let q := env.facts.rw q
  let qNames ← quantumNames env qs
  let (lhsCl, lhsQs) ← match lhs? with
    | some l => do let (c, qs) ← a.answer.split (some l) ref; pure (c, ← bindNames env qs)
    | none =>
      unless a.answer.isClassical do
        throwErrorAt ref "the answer carries quantum data: bind it, `x <- …`, and use it or `drop` it"
      pure (← `(_), #[])
  let facts := (lhs?.map env.rebind).getD env.facts
  let (Q, U) := (← a.payload.clTy, ← a.answer.clTy)
  let M := env.M
  if !a.hybrid then
    -- a classical port: the question prepared at the front, the answer looked at there
    let Γ ← listOf env.M env.objs
    let body ← genQ { env with facts } rest k?
    return ← precompAll #[← `(ACLang.intro [] $Γ (AC.Register.point (C := $M) ($q : $Q)))]
      (← `(ACLang.callAt (P := $inner) $(a.port) $Γ (ACLang.caseAt $U [] $Γ fun $lhsCl:term => $body)))
  -- a hybrid port: the question's quantum parts brought to the front, packed beside its register
  let (perm, Γ') ← arrangeTo env.M env.Γ (qNames ++ env.names.filter (!qNames.contains ·))
  let qin ← listOf env.M ((Γ'[:qNames.size].toArray).map (·.obj))
  let restV := Γ'[qNames.size:].toArray
  let restL ← listOf env.M (restV.map (·.obj))
  let qout ← listOf env.M a.answer.qus
  let ms := perm ++ #[← `((ACLang.appendIso $qin $restL).hom),
    ← `(ACLang.intro [] (ACLang.ctx $qin :: $restL) (AC.Register.point (C := $M) ($q : $Q))),
    ← `((ACLang.pairAt [] $restL (AC.reg $M $Q) (ACLang.ctx $qin)).hom)]
  let Γ'' := (lhsQs.zip a.answer.qus).map (fun (n, o) => ({ name := n, obj := o } : QVar)) ++ restV
  let body ← genQ { env with Γ := Γ'', facts } rest k?
  precompAll ms (← `(ACLang.callAt (P := $inner) $(a.port) $restL
    (AC.Prog.precomp (ACLang.appendIso (AC.reg $M $U :: $qout) $restL).inv
      (ACLang.caseAt $U [] ($qout ++ $restL) fun $lhsCl:term => $body))))

/-- `x <- op a q`: apply an operation, a measurement if it lands in a register. -/
partial def genOp (env : QEnv) (lhs e : Syntax) (rest : List Syntax)
    (k? : Option (QEnv → CommandElabM Term)) : CommandElabM Term := do
  let (head, args) := if e.isOfKind ``app then (e[0]!, e[1]!.getArgs) else (e, #[])
  let isQ (a : Syntax) : Bool := a.isIdent && env.has a.getId
  let (qArgs, clArgs) := (args.filter isQ, args.filter (!isQ ·))
  for c in clArgs do checkClassical env c
  let clArgs := clArgs.map fun c => (env.facts.rw ⟨c⟩).raw
  let qNames ← quantumNames env qArgs
  let opTerm : Term := if clArgs.isEmpty then ⟨head⟩ else ⟨mkNode ``app #[head, mkNullNode clArgs]⟩
  -- whether the result is a register depends on the operation's type only: classical arguments that are
  -- variables of the body are not in scope here, so look at the function alone then
  let classical ← try landsInRegister env.params opTerm catch _ => landsInRegister env.params head
  let op ← fresh
  -- the morphisms up to the result, the context around it, and its position
  let (ms, Γr, pos) ← do
    if qNames.isEmpty then
      pure (#[← `(ACLang.intro $(← listOf env.M env.objs) [] $op)], env.Γ, env.Γ.size)
    else if h : qNames.size = 1 then
      let some i := env.Γ.findIdx? (·.name == qNames[0]) | throwError "internal"
      let (Γ₁, Γ₂) := (env.Γ[:i].toArray, env.Γ[i+1:].toArray)
      pure (#[← `(ACLang.mapAt $(← listOf env.M (Γ₁.map (·.obj))) $(← listOf env.M (Γ₂.map (·.obj))) $op)],
        Γ₁ ++ Γ₂, i)
    else
      let (perm, Γ') ← arrangeTo env.M env.Γ (qNames ++ env.names.filter (!qNames.contains ·))
      let restO ← listOf env.M ((Γ'[qNames.size:].toArray).map (·.obj))
      let mut objs := (Γ'[:qNames.size].toArray).map (·.obj)
      let mut ms := perm
      -- paired from the right: `A₁ ⊗ (A₂ ⊗ … ⊗ Aₖ)`
      while objs.size > 1 do
        let n := objs.size
        let (pre, a, b) := (objs[:n-2].toArray, objs[n-2]!, objs[n-1]!)
        ms := ms.push (← `((ACLang.pairAt $(← listOf env.M pre) $restO $a $b).hom))
        objs := pre.push (← `(CategoryTheory.MonoidalCategoryStruct.tensorObj $a $b))
      ms := ms.push (← `(ACLang.mapAt [] $restO $op))
      pure (ms, Γ'[qNames.size:].toArray, 0)
  let (Γ₁, Γ₂) := (Γr[:pos].toArray, Γr[pos:].toArray)
  let body ← if classical then do
      checkClassical env lhs
      `(ACLang.caseAt _ $(← listOf env.M (Γ₁.map (·.obj))) $(← listOf env.M (Γ₂.map (·.obj)))
          fun $(⟨lhs⟩):term => $(← genQ { env with Γ := Γr, facts := env.rebind lhs } rest k?))
    else do
      let #[n] ← bindNames env #[lhs] | throwError "internal"
      genQ { env with Γ := Γ₁.push { name := n, obj := ← `(ACLang.cod $op) } ++ Γ₂ } rest k?
  `(let $op := $opTerm; $(← precompAll ms body))

/-- The rest of a body as a Lean function of the classical fields: a join point. -/
partial def joinPoint (env : QEnv) : CommandElabM (Array Term × Array Term) := do
  if env.clFields.isEmpty then return (#[← `((_ : Unit))], #[← `(())])
  return (← env.clFields.mapM fun f => `(($(f.pat) : $(f.type))), env.clFields.map (·.pat))

/-- The rest after a body that does not reply: the quantum data it holds rearranged as `env` held
it, then `k` of the classical fields. -/
partial def rejoin (env : QEnv) (ref : Syntax) (what : String) (k : QEnv → CommandElabM Term) :
    QEnv → CommandElabM Term := fun envB => do
  unless envB.names.size == env.names.size && env.names.all envB.names.contains do
    throwErrorAt ref "{what} holds the same quantum data after as before"
  precompAll (← arrangeTo env.M envB.Γ env.names).1 (← k envB)

/-- `when c : …`. -/
partial def genWhenQ (env : QEnv) (s : Syntax) (rest : List Syntax)
    (k? : Option (QEnv → CommandElabM Term)) : CommandElabM Term := do
  let c := s[1]!
  let ct ← AcSpec.condToTerm c
  let body := bodyStmts s[3]!
  checkClassical env c
  if endsInReply body then
    let alt ← genQ env body.toList none
    if c.isOfKind ``AcSpec.isNoneStx then
      let v ← fresh
      let more ← genQ { env with facts := (.value c[0]!, v) :: env.facts } rest k?
      return ← `(match $(env.facts.rw ⟨c[0]!⟩):term with
        | none => $alt
        | some $v:ident => $more)
    if c.isOfKind ``AcSpec.isEmptyStx then
      let (h, t) := (← fresh, ← fresh)
      let more ← genQ { env with facts := (.head c[0]!, h) :: (.tail c[0]!, t) :: env.facts } rest k?
      return ← `(match $(env.facts.rw ⟨c[0]!⟩):term with
        | [] => $alt
        | $h:ident :: $t:ident => $more)
    let more ← genQ env rest k?
    return ← `(if $(env.facts.rw ct) then $alt else $more)
  -- a body that does not reply: then the rest, through a join point
  let kn ← fresh
  let (bs, args) ← joinPoint env
  let bodyT ← genQ env body.toList (rejoin env s "a `when` that does not reply" fun envB => do
    `($kn $((← joinPoint envB).2)*))
  let more ← genQ { env with facts := [] } rest k?
  `(let $kn:ident := fun $bs* => $more
    if $(env.facts.rw ct) then $bodyT else $kn $args*)

/-- `for x in xs : …`: a classical loop, threading the classical fields. -/
partial def genForQ (env : QEnv) (s : Syntax) (rest : List Syntax)
    (k? : Option (QEnv → CommandElabM Term)) : CommandElabM Term := do
  checkClassical env s[3]!
  let body := bodyStmts s[5]!
  if endsInReply body then throwErrorAt s "a loop body cannot reply"
  let σ ← prodTy (env.clFields.map (·.type))
  let st ← prodVal (env.clFields.map (·.pat))
  let kn ← fresh
  let bodyT ← genQ env body.toList (rejoin env s "each round of a loop" fun envB => do
    `($kn $(← prodVal (envB.clFields.map (·.pat)))))
  let more ← genQ { env with facts := [] } rest k?
  `(ACLang.forEach $(env.facts.rw ⟨s[3]!⟩) ($st : $σ) (fun $(⟨s[1]!⟩):ident ($st : $σ) $kn:ident => $bodyT)
      (fun ($st : $σ) => $more))

end

/-! ## Around a body -/

/-- The program answering a question, around its bodies: the question's classical part looked at,
the classical fields read, then `body` of the classical part, the quantum parts at the front of
the context. -/
def wrapQ (env : QEnv) (hybridIn : Bool) (payload : Shape) (body : Term → CommandElabM Term) :
    CommandElabM Term := do
  let M := env.M
  let qin ← listOf M payload.qus
  let st ← stateList env
  let qf ← listOf M (env.qFields.map (·.obj))
  let Ts ← regTysOf M env.clFields
  let v ← fresh
  let inner ← `(ACLang.readAll $qin $qf $Ts fun $(← tupleOf (env.clFields.map (·.pat))):term =>
    $(← body v))
  let looked ← `(ACLang.caseAt $(← payload.clTy) [] ($qin ++ $st) fun $v:ident => $inner)
  if hybridIn then `(AC.Prog.precomp (ACLang.join (AC.reg $M $(← payload.clTy) :: $qin) $st).hom $looked)
  else pure looked

/-- Prepare the state: classical fields as Lean values, quantum fields by their preparations; then
the classical fields into their registers. -/
partial def genInitQ (M : Term) (fields : Array (Field × Bool)) (cl : Array Field) (i : Nat)
    (Γ : Array Term) : CommandElabM Term := do
  let some (f, q) := fields[i]? | do
    `(AC.Prog.ret (ACLang.writeAll [] $(← listOf M Γ) $(← regTysOf M cl) $(← tupleOf (cl.map (·.pat)))))
  if q then
    if f.draw then throwErrorAt f.init "quantum data is prepared, not drawn: `state q : Q := prep …`"
    return ← precompAll #[← `(ACLang.intro $(← listOf M Γ) [] ($(f.init) : Quiver.Hom (CategoryTheory.MonoidalCategoryStruct.tensorUnit $M) $(f.type)))]
      (← genInitQ M fields cl (i + 1) (Γ.push f.type))
  let rest ← genInitQ M fields cl (i + 1) Γ
  if f.draw then
    unless f.init.raw.isOfKind ``AcSpec.uniformStx do
      throwErrorAt f.init "here a draw is uniform, `uniform T`"
    return ← `(ACLang.sampleAt $(f.type) $(← listOf M Γ) fun $(f.pat):term => $rest)
  `(let $(f.pat):term := ($(f.init) : $(f.type)); $rest)

end ACLang.Elab
