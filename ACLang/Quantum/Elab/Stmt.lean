/-
# Bodies that hold quantum data

A declaration that holds quantum data — a state field, or a question or an answer carrying an object
of the model — compiles each body to a flat hybrid program (`ACLang.HProg`). Two kinds of data are
kept apart:

* **classical data is Lean.** The state's classical fields are packed in one structure/type `N.State`,
  destructuring on entry and packing back at `reply`; a classical answer or measurement outcome is a
  plain Lean variable. `let`, `when`, `for` are Lean's own;
* **quantum data is tracked linearly.** The elaborator tracks which quantum values the program holds,
  in order, as a single right-nested tensor product `qTensor`, and emits minimal monoidal
  rearrangements (`α`, `β`, `λ`, `ρ`) when needed. A quantum value is used once: an operation
  consumes its inputs, a reply what it answers with. Nothing is discarded unless the specification
  says `drop`, and no classical expression reads quantum data.

**Operations are Lean terms.** `x <- op a q` applies the morphism `op a` to the quantum values `q`
among the arguments, in order. Its result is classical exactly when the morphism lands in a register:
a measurement. One that takes no quantum value is a preparation.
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

/-- Right-nested tensor product `A₁ ⊗ … ⊗ Aₙ`, or `𝟙_ M`. -/
def qTensor (M : Term) (qs : Array Term) : CommandElabM Term := do
  nestR qs (fun a b => `(CategoryTheory.MonoidalCategoryStruct.tensorObj $a $b))
    (← `(CategoryTheory.MonoidalCategoryStruct.tensorUnit $M))

namespace Shape

/-- The classical components. -/
def cls (s : Shape) : Array Term := s.parts.filterMap fun | .cl t => some t | _ => none
/-- The quantum components. -/
def qus (s : Shape) : Array Term := s.parts.filterMap fun | .qu o => some o | _ => none
/-- The classical components, as one type, `Unit` when there are none. -/
def clTy (s : Shape) : CommandElabM Term := prodTy s.cls
/-- Whether the shape holds no quantum data. -/
def isClassical (s : Shape) : Bool := s.qus.isEmpty
/-- The optional quantum carrier (`none` if purely classical, `some (qTensor M qus)` otherwise). -/
def qOpt (s : Shape) (M : Term) : CommandElabM Term := do
  if s.qus.isEmpty then `(Option.none) else `(Option.some $(← qTensor M s.qus))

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

/-! ## Monoidal wire rearrangements on `qTensor` -/

/-- Compose two optional morphisms (`none` = identity). -/
def compOpt (f? g? : Option Term) : CommandElabM (Option Term) :=
  match f?, g? with
  | none, x | x, none => pure x
  | some f, some g => some <$> `(CategoryTheory.CategoryStruct.comp $f $g)

/-- Wrap an `HProg` with an optional channel morphism (`none` = no `.map` node). -/
def wrapMap (f? : Option Term) (k : Term) : CommandElabM Term :=
  match f? with
  | none => pure k
  | some f => `(ACLang.HProg.map $f $k)

/-- Unpack `qTensor M A ⊗ qTensor M B ⟶ qTensor M (A ++ B)` (`none` when already definitionally equal). -/
partial def unpackPair (M : Term) (A B : Array Term) : CommandElabM (Option Term) := do
  if A.isEmpty then
    return some (← `(CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategory.leftUnitor $(← qTensor M B))))
  if B.isEmpty then
    return some (← `(CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategory.rightUnitor $(← qTensor M A))))
  if A.size == 1 then return none
  let a := A[0]!
  let rest := A[1:].toArray
  let assoc ← `(CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategory.associator
    $a $(← qTensor M rest) $(← qTensor M B)))
  let inner? ← unpackPair M rest B
  let innerW? ← inner?.mapM fun f => `(CategoryTheory.MonoidalCategoryStruct.whiskerLeft $a $f)
  compOpt (some assoc) innerW?

/-- Pack `qTensor M (A ++ B) ⟶ qTensor M A ⊗ qTensor M B` (`none` when already definitionally equal). -/
partial def packPair (M : Term) (A B : Array Term) : CommandElabM (Option Term) := do
  if A.isEmpty then
    return some (← `(CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategory.leftUnitor $(← qTensor M B))))
  if B.isEmpty then
    return some (← `(CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategory.rightUnitor $(← qTensor M A))))
  if A.size == 1 then return none
  let a := A[0]!
  let rest := A[1:].toArray
  let inner? ← packPair M rest B
  let innerW? ← inner?.mapM fun f => `(CategoryTheory.MonoidalCategoryStruct.whiskerLeft $a $f)
  let assoc ← `(CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategory.associator
    $a $(← qTensor M rest) $(← qTensor M B)))
  compOpt innerW? (some assoc)

/-- Bring the `i`-th object of `Γ` to the front:
`qTensor M Γ ⟶ qTensor M (#[Γ[i]] ++ Γ[:i] ++ Γ[i+1:])`. -/
partial def pullFront (M : Term) (Γ : Array Term) (i : Nat) : CommandElabM (Option Term) := do
  if i == 0 then return none
  let a := Γ[0]!
  let rest := Γ[1:].toArray
  let x := Γ[i]!
  let tail := rest[:i - 1].toArray ++ rest[i:].toArray
  let step1? ← (← pullFront M rest (i - 1)).mapM fun f =>
    `(CategoryTheory.MonoidalCategoryStruct.whiskerLeft $a $f)
  let step2 ← if tail.isEmpty then
      `(CategoryTheory.Iso.hom (CategoryTheory.BraidedCategory.braiding $a $x))
    else do
      let t ← qTensor M tail
      `(CategoryTheory.CategoryStruct.comp
          (CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategory.associator $a $x $t))
          (CategoryTheory.CategoryStruct.comp
            (CategoryTheory.MonoidalCategoryStruct.whiskerRight
              (CategoryTheory.Iso.hom (CategoryTheory.BraidedCategory.braiding $a $x)) $t)
            (CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategory.associator $x $a $t))))
  compOpt step1? (some step2)

/-! ## Where a body is generated -/

/-- A quantum value held: its name, and its object. -/
structure QVar where
  /-- The value's name. -/
  name : Name
  /-- Its object. -/
  obj : Term
deriving Inhabited

/-- A question asked inside: its port and its shapes. -/
structure Ask where
  /-- The port asked. -/
  port : Term
  /-- The shape of the question's payload. -/
  payload : Shape
  /-- The shape of its answer. -/
  answer : Shape

/-- How a declaration's classical state `N.State` is represented. -/
inductive StateFmt where
  /-- Zero classical fields: `Unit`. -/
  | unit
  /-- Named `structure N.State` (when every field pattern is a single identifier). -/
  | struct (ty : Term)
  /-- Right-nested tuple (fallback when a field pattern is a tuple). -/
  | tuple (ty : Term)
deriving Inhabited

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
  /-- The classical fields, as declared: Lean locals, destructured from `N.State` on entry. -/
  clFields : Array Field
  /-- How `N.State` is packed/unpacked. -/
  stateFmt : StateFmt := .unit
  /-- What the dominating guards established (**S9**). -/
  facts : Facts := []
  /-- The answer being produced. -/
  answer : Shape := {}
  /-- Reads a question asked inside, when the syntax is one. -/
  ask? : Option (Syntax → CommandElabM (Option Ask)) := none
  /-- Declared helper definitions (`name ↦ N.name : State → HProg I QState QState State`). -/
  helpers : Array (Name × Term) := #[]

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

/-- The pattern destructuring `st : N.State` into the classical fields' local names. -/
def statePat (e : QEnv) : CommandElabM Term := do
  match e.stateFmt with
  | .unit => `(_)
  | .struct _ =>
    let pats := e.clFields.map (·.pat)
    `(⟨$pats,*⟩)
  | .tuple _ => prodVal (e.clFields.map (·.pat))

/-- The expression packing the classical fields' local values back into `N.State`. -/
def packState (e : QEnv) : CommandElabM Term := do
  match e.stateFmt with
  | .unit => `(())
  | .struct ty =>
    let pats := e.clFields.map (·.pat)
    `((⟨$pats,*⟩ : $ty))
  | .tuple ty => `(($(← prodVal (e.clFields.map (·.pat))) : $ty))

/-- The state type `N.State`. -/
def stateTy (e : QEnv) : CommandElabM Term :=
  match e.stateFmt with
  | .unit => `(Unit)
  | .struct ty | .tuple ty => pure ty

end QEnv

/-- Every identifier in a piece of syntax. -/
partial def idents (s : Syntax) : Array Name :=
  if s.isIdent then #[s.getId] else s.getArgs.foldl (fun acc a => acc ++ idents a) #[]

/-- A classical expression must not read quantum data. -/
def checkClassical (env : QEnv) (e : Syntax) : CommandElabM Unit := do
  for n in idents e do
    if env.has n || env.isQField n then
      throwErrorAt e "`{n}` is quantum data, and a classical expression would copy it: measure it, \
        or pass it to an operation"

/-- Rearrange `Γ` into the order `target`: each moved value pulled to the front with `pullFront`. -/
def arrangeTo (M : Term) (Γ : Array QVar) (target : Array Name) :
    CommandElabM (Option Term × Array QVar) := do
  let mut Γ := Γ
  let mut mor? : Option Term := none
  let mut keep := 0
  let mut j := Γ.size
  while keep < target.size do
    let t := target[target.size - 1 - keep]!
    let some i := (List.range j).reverse.find? (Γ[·]!.name == t) | break
    j := i
    keep := keep + 1
  for n in (target[:target.size - keep].toArray).reverse do
    let some i := Γ.findIdx? (·.name == n) | throwError "internal: `{n}` is not held"
    if i != 0 then
      let f? ← pullFront M (Γ.map (·.obj)) i
      mor? ← compOpt mor? f?
      Γ := #[Γ[i]!] ++ Γ[:i].toArray ++ Γ[i + 1:].toArray
  return (mor?, Γ)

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

/-- `reply` with the classical value `u` and the quantum values `qs`: rearrange to `qs ++ qFields`,
pack into `J.qOutObj j ⊗ Q`, and `HProg.pure (u, st)`. -/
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
  let (perm?, _) ← arrangeTo env.M env.Γ target
  let pack? ← packPair env.M env.answer.qus (env.qFields.map (·.obj))
  let mor? ← compOpt perm? pack?
  let U ← env.answer.clTy
  wrapMap mor? (← `(ACLang.HProg.pure (($u : $U), $(← env.packState))))

mutual

/-- **A body, as a flat hybrid program (`HProg`).** `k?` is what follows a body that does not reply. -/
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
      `(ACLang.HProg.draw $(⟨d[1]!⟩) inferInstance inferInstance inferInstance fun $(⟨s[0]!⟩):term =>
          $(← genQ { env with facts := env.rebind s[0]! } rest k?))
    | ``AcSpec.sBind =>
      if (optGroup s[3]!).isSome then throwErrorAt s "`using` runs classical code"
      if let some (a, arg) ← askOf env s[2]! then return ← genCall env s a arg (some s[0]!) rest k?
      genOp env s[0]! s[2]! rest k?
    | ``AcSpec.sCall =>
      if (optArg s[1]!).isNone then
        if let some (_, hTerm) := env.helpers.find? (·.1 == s[0]!.getId) then
          for f in env.qFields do
            unless env.has f.name do
              throwErrorAt s "helper `{s[0]!.getId}` requires quantum field `{f.name}` to be held"
          let extra := env.Γ.filter fun v => !env.isQField v.name
          let (perm?, _) ← arrangeTo env.M env.Γ (extra.map (·.name) ++ env.qFields.map (·.name))
          let st ← env.packState
          let stPat ← env.statePat
          let Γafter := extra ++ env.qFields
          let more ← genQ { env with Γ := Γafter, facts := [] } rest k?
          if extra.isEmpty then
            return ← wrapMap perm? (← `(ACLang.HProg.bind ($hTerm $st) fun $stPat:term => $more))
          else
            let extraO := extra.map (·.obj)
            let qfO := env.qFields.map (·.obj)
            let E ← qTensor env.M extraO
            let p? ← packPair env.M extraO qfO
            let u? ← unpackPair env.M extraO qfO
            let pre? ← compOpt perm? p?
            let body ← wrapMap u? more
            return ← wrapMap pre? (← `(ACLang.HProg.bind (ACLang.HProg.whiskerL $E ($hTerm $st)) fun $stPat:term => $body))
      let some ask := env.ask? | throwErrorAt s "a resource asks nothing: questions are asked by converters"
      let some a ← ask s[0]! | throwErrorAt s[0]! "no question `{s[0]!.getId}` inside"
      genCall env s a (optArg s[1]!) none rest k?
    | ``AcSpec.sDrop =>
      let n := s[1]!.getId
      let some i := env.Γ.findIdx? (·.name == n) | throwErrorAt s[1]! "`{n}` is not quantum data held here"
      let f? ← pullFront env.M env.objs i
      let restV := env.Γ[:i].toArray ++ env.Γ[i + 1:].toArray
      let aObj := env.Γ[i]!.obj
      let disc ← if restV.isEmpty then
          `(AC.Affine.discard $aObj)
        else do
          let R ← qTensor env.M (restV.map (·.obj))
          `(CategoryTheory.CategoryStruct.comp
              (CategoryTheory.MonoidalCategoryStruct.whiskerRight (AC.Affine.discard $aObj) $R)
              (CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategory.leftUnitor $R)))
      let mor? ← compOpt f? (some disc)
      wrapMap mor? (← genQ { env with Γ := restV } rest k?)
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
  let Q ← a.payload.clTy
  -- Arrange the call's quantum inputs to the front, then pack as `qTensor rest ⊗ I.qInObj port`.
  let (perm?, Γ') ← arrangeTo env.M env.Γ (qNames ++ env.names.filter (!qNames.contains ·))
  let qInObjs := (Γ'[:qNames.size].toArray).map (·.obj)
  let restV := Γ'[qNames.size:].toArray
  let restObjs := restV.map (·.obj)
  let restT ← qTensor env.M restObjs
  let pre1? ← if qInObjs.isEmpty then
      some <$> `(CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategory.rightUnitor $restT))
    else do
      let p? ← packPair env.M qInObjs restObjs
      let b ← `(CategoryTheory.Iso.hom (CategoryTheory.BraidedCategory.braiding $(← qTensor env.M qInObjs) $restT))
      compOpt p? (some b)
  let pre := (← compOpt perm? pre1?).getD (← `(CategoryTheory.CategoryStruct.id _))
  -- Unpack `qTensor rest ⊗ I.qOutObj port` into `qTensor (ans.qus ++ rest)`.
  let post? ← if a.answer.qus.isEmpty then
      some <$> `(CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategory.rightUnitor $restT))
    else do
      let b ← `(CategoryTheory.Iso.hom (CategoryTheory.BraidedCategory.braiding $restT $(← qTensor env.M a.answer.qus)))
      let u? ← unpackPair env.M a.answer.qus restObjs
      compOpt (some b) u?
  let Γ'' := (lhsQs.zip a.answer.qus).map (fun (n, o) => ({ name := n, obj := o } : QVar)) ++ restV
  let body ← wrapMap post? (← genQ { env with Γ := Γ'', facts } rest k?)
  `(ACLang.HProg.ask $(a.port) ($q : $Q) $pre fun $lhsCl:term => $body)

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
  let classical ← try landsInRegister env.params opTerm catch _ => landsInRegister env.params head
  let op ← fresh
  let M := env.M
  let unit ← `(CategoryTheory.MonoidalCategoryStruct.tensorUnit $M)
  let finish (pre? : Option Term) (restV : Array QVar) : CommandElabM Term := do
    if restV.isEmpty then
      if classical then
        checkClassical env lhs
        let body ← genQ { env with Γ := #[], facts := env.rebind lhs } rest k?
        let mStep ← `(CategoryTheory.CategoryStruct.comp $op
          (CategoryTheory.CategoryStruct.comp
            (CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategory.leftUnitor _))
            (CategoryTheory.MonoidalCategoryStruct.whiskerLeft $unit
              (CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategory.rightUnitor _)))))
        let f := (← compOpt pre? (some mStep)).getD mStep
        `(ACLang.HProg.meas _ inferInstance $f fun $(⟨lhs⟩):term =>
            ACLang.HProg.map (CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategory.leftUnitor $unit)) $body)
      else if let some elems := tupleElems lhs then
        unless elems.size == 2 do
          throwErrorAt lhs "quantum operation unpacking expects a pair `(a, b)`"
        let #[n₁, n₂] ← bindNames env elems | throwError "internal"
        let Γn := #[{ name := n₁, obj := ← `(ACLang.codL $op) },
                    { name := n₂, obj := ← `(ACLang.codR $op) }]
        let f? ← compOpt pre? (some op)
        wrapMap f? (← genQ { env with Γ := Γn } rest k?)
      else
        let #[n] ← bindNames env #[lhs] | throwError "internal"
        let Γn := #[{ name := n, obj := ← `(ACLang.cod $op) }]
        let f? ← compOpt pre? (some op)
        wrapMap f? (← genQ { env with Γ := Γn } rest k?)
    else
      let R ← qTensor M (restV.map (·.obj))
      if classical then
        checkClassical env lhs
        let body ← genQ { env with Γ := restV, facts := env.rebind lhs } rest k?
        let mStep ← `(CategoryTheory.CategoryStruct.comp
          (CategoryTheory.MonoidalCategoryStruct.whiskerRight $op $R)
          (CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategory.leftUnitor _)))
        let f := (← compOpt pre? (some mStep)).getD mStep
        `(ACLang.HProg.meas _ inferInstance $f fun $(⟨lhs⟩):term =>
            ACLang.HProg.map (CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategory.leftUnitor $R)) $body)
      else if let some elems := tupleElems lhs then
        unless elems.size == 2 do
          throwErrorAt lhs "quantum operation unpacking expects a pair `(a, b)`"
        let #[n₁, n₂] ← bindNames env elems | throwError "internal"
        let o₁ ← `(ACLang.codL $op)
        let o₂ ← `(ACLang.codR $op)
        let Γn := #[{ name := n₁, obj := o₁ }, { name := n₂, obj := o₂ }] ++ restV
        let step1 ← `(CategoryTheory.MonoidalCategoryStruct.whiskerRight $op $R)
        let unp? ← unpackPair M #[o₁, o₂] (restV.map (·.obj))
        let step ← (← compOpt (some step1) unp?).getDM (pure step1)
        let f? ← compOpt pre? (some step)
        wrapMap f? (← genQ { env with Γ := Γn } rest k?)
      else
        let #[n] ← bindNames env #[lhs] | throwError "internal"
        let Γn := #[{ name := n, obj := ← `(ACLang.cod $op) }] ++ restV
        let step ← `(CategoryTheory.MonoidalCategoryStruct.whiskerRight $op $R)
        let f? ← compOpt pre? (some step)
        wrapMap f? (← genQ { env with Γ := Γn } rest k?)
  let code ← do
    if qNames.isEmpty then
      if env.Γ.isEmpty then
        finish none #[]
      else
        let R ← qTensor M env.objs
        let pre ← `(CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategory.leftUnitor $R))
        finish (some pre) env.Γ
    else
      let (perm?, Γ') ← arrangeTo M env.Γ (qNames ++ env.names.filter (!qNames.contains ·))
      let qInObjs := (Γ'[:qNames.size].toArray).map (·.obj)
      let restV := Γ'[qNames.size:].toArray
      if restV.isEmpty then
        finish perm? #[]
      else
        let p? ← packPair M qInObjs (restV.map (·.obj))
        finish (← compOpt perm? p?) restV
  `(let $op := $opTerm; $code)

/-- The rest after a body that does not reply: rearrange held quantum data back to `env.Γ`, then `k`. -/
partial def rejoin (env : QEnv) (ref : Syntax) (what : String) (k : QEnv → CommandElabM Term) :
    QEnv → CommandElabM Term := fun envB => do
  unless envB.names.size == env.names.size && env.names.all envB.names.contains do
    throwErrorAt ref "{what} holds the same quantum data after as before"
  let (perm?, _) ← arrangeTo env.M envB.Γ env.names
  wrapMap perm? (← k envB)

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
  -- a body that does not reply: then the rest, through a join point taking `N.State`
  let kn ← fresh
  let stPat ← env.statePat
  let stTy ← env.stateTy
  let bodyT ← genQ env body.toList (rejoin env s "a `when` that does not reply" fun envB => do
    `($kn $(← envB.packState)))
  let more ← genQ { env with facts := [] } rest k?
  let st ← env.packState
  `(let $kn:ident : $stTy → _ := fun $stPat:term => $more
    if $(env.facts.rw ct) then $bodyT else $kn $st)

/-- `for x in xs : …`: a classical loop via `HProg.forEach`, threading `N.State`. -/
partial def genForQ (env : QEnv) (s : Syntax) (rest : List Syntax)
    (k? : Option (QEnv → CommandElabM Term)) : CommandElabM Term := do
  checkClassical env s[3]!
  let body := bodyStmts s[5]!
  if endsInReply body then throwErrorAt s "a loop body cannot reply"
  let stPat ← env.statePat
  let bodyT ← genQ env body.toList (rejoin env s "each round of a loop" fun envB => do
    `(ACLang.HProg.pure $(← envB.packState)))
  let more ← genQ { env with facts := [] } rest k?
  let st ← env.packState
  `((ACLang.HProg.forEach $(env.facts.rw ⟨s[3]!⟩) $st
      (fun $(⟨s[1]!⟩):ident $stPat:term => $bodyT)).bind fun $stPat:term => $more)

end

/-! ## Around a body -/

/-- **A body as a flat `HProg` handler**:
`q : Q → st : S → HProg I (qInObj ⊗ Q) (qOutObj ⊗ Q) (A × S)`. -/
def handlerQ (env : QEnv) (payload : Shape) (I QObj : Term) (body : Term → CommandElabM Term) :
    CommandElabM (Term × Term) := do
  let M := env.M
  let qInO ← qTensor M payload.qus
  let qOutO ← qTensor M env.answer.qus
  let QCl ← payload.clTy
  let ACl ← env.answer.clTy
  let stTy ← env.stateTy
  let stPat ← env.statePat
  let v ← fresh
  let entry? ← unpackPair M payload.qus (env.qFields.map (·.obj))
  let ty ← `($QCl → $stTy → ACLang.HProg $I
    (CategoryTheory.MonoidalCategoryStruct.tensorObj $qInO $QObj)
    (CategoryTheory.MonoidalCategoryStruct.tensorObj $qOutO $QObj)
    ($ACl × $stTy))
  let fn ← `(fun ($v:ident : $QCl) ($stPat:term : $stTy) => $(← wrapMap entry? (← body v)))
  return (ty, fn)

/-- Prepare the initial state as `HProg QIface.empty (𝟙_ M) Q S`. -/
partial def genInitQ (env : QEnv) (fields : Array (Field × Bool)) (i : Nat)
    (Γ : Array QVar) : CommandElabM Term := do
  let M := env.M
  let some (f, isQ) := fields[i]? | do
    let (perm?, _) ← arrangeTo M Γ (env.qFields.map (·.name))
    wrapMap perm? (← `(ACLang.HProg.pure $(← env.packState)))
  if isQ then
    if f.draw then throwErrorAt f.init "quantum data is prepared, not drawn: `state q : Q := prep …`"
    let prep ← `(($(f.init) : Quiver.Hom (CategoryTheory.MonoidalCategoryStruct.tensorUnit $M) $(f.type)))
    let qv : QVar := { name := f.pat.raw.getId, obj := f.type }
    if Γ.isEmpty then
      let rest ← genInitQ env fields (i + 1) #[qv]
      return ← `(ACLang.HProg.map $prep $rest)
    else
      let G ← qTensor M (Γ.map (·.obj))
      let step ← `(CategoryTheory.CategoryStruct.comp
        (CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategory.leftUnitor $G))
        (CategoryTheory.MonoidalCategoryStruct.whiskerRight $prep $G))
      let rest ← genInitQ env fields (i + 1) (#[qv] ++ Γ)
      return ← `(ACLang.HProg.map $step $rest)
  let rest ← genInitQ env fields (i + 1) Γ
  if f.draw then
    unless f.init.raw.isOfKind ``AcSpec.uniformStx do
      throwErrorAt f.init "here a draw is uniform, `uniform T`"
    return ← `(ACLang.HProg.draw $(f.type) inferInstance inferInstance inferInstance fun $(f.pat):term => $rest)
  `(let $(f.pat):term := ($(f.init) : $(f.type)); $rest)

end ACLang.Elab
