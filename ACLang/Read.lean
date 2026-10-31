/-
# A declaration, read

What is *written*, as data: a resource's faces and their questions, its state fields and its rules,
read off the syntax once (`readItems`). Every later step works on this, never on raw positions in the
syntax tree. Declarations are recorded by name (`resourceExt`), so that `resource X := Y with …` can
rebuild `Y`.

**What a guard established (S9).** `x value`, `xs head`, `xs tail` and `m[k]` are read only where a
dominating guard established them. A guard records a *fact* — what was established, and the local
it is read as — and a body is generated with the facts in force substituted (`Facts.subst`).
-/
import ACLang.Syntax

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-! ## The declaration -/

/-- A question: `tag payload => reply answer`. -/
structure Question where
  /-- The question's tag. -/
  tag : Name
  /-- Its payload type, if any. -/
  payload : Option Term
  /-- The reply's tag. -/
  reply : Name
  /-- Its answer type, if any. -/
  answer : Option Term
  /-- The syntax it was read from. -/
  ref : Syntax
deriving Inhabited

/-- A face — a port — and its questions. -/
structure Face where
  /-- The face's name. -/
  name : Name
  /-- Its questions. -/
  questions : Array Question
  /-- The resource whose `F.Tag` its ports are, when it is not the one it is a face of: a system's
  faces are those its protocol builds. -/
  owner : Option Name := none
  /-- Whether its questions may carry quantum data: a `QIface`, not a `CIface`. -/
  hybrid : Bool := false
deriving Inhabited

/-- A state field: a pattern (a name, or a tuple of names), its type, and how it starts — given, or
drawn. -/
structure Field where
  /-- The pattern: a name, or a tuple of names. -/
  pat : Term
  /-- Its type. -/
  type : Term
  /-- How it starts: the given value, or the distribution it is drawn from. -/
  init : Term
  /-- Whether it is drawn, rather than given. -/
  draw : Bool

/-- A rule, at one face. -/
structure Rule where
  /-- The rule's name. -/
  name : Name
  /-- The face it answers at. -/
  face : Name
  /-- The question it answers. -/
  tag : Name
  /-- The pattern binding the payload, if any. -/
  pat : Option Term
  /-- Its `requires` guard, if any. -/
  guard : Option Term
  /-- Its statements. -/
  body : Array Syntax
  /-- The syntax it was read from. -/
  ref : Syntax
deriving Inhabited

/-- A resource, or a converter's or simulator's items: faces, fields, rules and handlers. -/
structure Items where
  /-- The faces. -/
  faces : Array Face := #[]
  /-- The state fields. -/
  fields : Array Field := #[]
  /-- The rules. -/
  rules : Array Rule := #[]
deriving Inhabited

/-! ## Reading -/

/-- The optional argument of a node, if present. -/
def optArg (s : Syntax) : Option Syntax :=
  if s.getNumArgs == 0 then none else some s[0]!

/-- An optional group of several components, if present. -/
def optGroup (s : Syntax) : Option Syntax :=
  if s.getNumArgs == 0 then none else some s

/-- The statements of a body. -/
def bodyStmts (b : Syntax) : Array Syntax := b[0]!.getArgs

/-- Every node of a kind below `s`. -/
partial def collectKind (k : SyntaxNodeKind) (s : Syntax) : Array Syntax :=
  if s.isOfKind k then #[s] else s.getArgs.foldl (fun acc a => acc ++ collectKind k a) #[]

/-- `F.Tag`, split. -/
def splitDotted (n : Name) : Option (Name × Name) :=
  match n.components with
  | [p, t] => some (p, t)
  | _ => none

/-- Read a question from its syntax. -/
def readQuestion (q : Syntax) : Question :=
  { tag := q[0]!.getId, payload := (optArg q[1]!).map (⟨·⟩), reply := q[3]!.getId,
    answer := (optArg q[4]!).map (⟨·⟩), ref := q }

/-- Substitute the face variable `i` by the face `p` in dotted names `i.Tag`. -/
partial def substFace (i p : Name) : Syntax → Syntax
  | s@(.ident info raw n pre) =>
    match n.components with
    | c :: rest =>
      if c == i then .ident info raw.toString.toRawSubstring (rest.foldl Name.append p) pre else s
    | [] => s
  | .node info k args => .node info k (args.map (substFace i p))
  | s => s

/-- A rule, at each face it is declared for. -/
def readRule (r : Syntax) : CommandElabM (Array Rule) := do
  let name := r[1]!.getId
  let mk (s : Syntax) : CommandElabM Rule := do
    let some (face, tag) := splitDotted s[1]!.getId
      | throwErrorAt s[1]! "expected `Face.Question`"
    return { name, face, tag, pat := (optArg s[2]!).map (⟨·⟩),
             guard := (optGroup s[3]!).map (fun g => ⟨g[1]!⟩), body := bodyStmts s[5]!, ref := r }
  match optGroup r[2]! with
  | none => return #[← mk r[4]!]
  | some p => (p[4]!.getSepArgs.map (·.getId)).mapM fun f => mk (substFace p[1]!.getId f r[4]!)

/-- Read the items of a resource. -/
def readItems (items : Array Syntax) : CommandElabM Items := do
  let mut it : Items := {}
  for i in items do
    match i.getKind with
    | ``AcSpec.ifaceOne =>
      it := { it with faces := it.faces.push { name := i[1]!.getId, questions := #[readQuestion i[3]!] } }
    | ``AcSpec.ifaceMany =>
      let qs := (collectKind ``AcSpec.question i[2]!).map readQuestion
      it := { it with faces := it.faces.push { name := i[1]!.getId, questions := qs } }
    | ``AcSpec.stateDef =>
      it := { it with fields := it.fields.push ⟨⟨i[1]!⟩, ⟨i[3]!⟩, ⟨i[5]!⟩, false⟩ }
    | ``AcSpec.stateDraw =>
      it := { it with fields := it.fields.push ⟨⟨i[1]!⟩, ⟨i[3]!⟩, ⟨i[5]!⟩, true⟩ }
    | ``AcSpec.rule => it := { it with rules := it.rules ++ (← readRule i) }
    | _ => throwErrorAt i "this item does not belong in a resource"
  return it

/-- The honest faces, in order, and `E`. -/
def Items.honest (it : Items) : Array Face := it.faces.filter (·.name != `E)

/-- The adversary's face, `E`: empty if not declared. -/
def Items.eve (it : Items) : Face := (it.faces.find? (·.name == `E)).getD { name := `E, questions := #[] }

/-- Does a body end by replying? -/
def endsInReply (ss : Array Syntax) : Bool :=
  (ss.back?.map (·.isOfKind ``AcSpec.sReply)).getD false

/-! ## Registries -/

/-- Strip source positions, so that syntax recorded in one file can be replayed in another. -/
partial def forImport : Syntax → Syntax
  | .node _ k args => .node .none k (args.map forImport)
  | .atom _ v => .atom .none v
  | .ident _ raw n pre => .ident .none raw n pre
  | .missing => .missing

/-- **A registry**: what was declared, by name. -/
abbrev Registry (α : Type) := SimplePersistentEnvExtension (Name × α) (NameMap α)

/-- A registry; `strip` makes an entry fit to replay in another file (`forImport` its syntax). -/
def mkRegistry {α : Type} (strip : α → α) (name : Name := by exact decl_name%) : IO (Registry α) :=
  registerSimplePersistentEnvExtension {
    name := name
    addEntryFn := fun m (n, a) => m.insert n a
    addImportedFn := (·.foldl (fun m a => a.foldl (fun m (n, x) => m.insert n (strip x)) m) {}) }

/-- Every resource declared so far, by name, with its source. -/
initialize resourceExt : Registry Syntax ← mkRegistry forImport

/-- Every resource's binders: its parameters, and the instances what it holds needs. -/
initialize resBindersExt : Registry (Array Syntax) ← mkRegistry (·.map forImport)

/-! ## What a guard established: S9 -/

/-- What was established, keyed by what is read: `value x`, `head xs`, `tail xs`, `get m k`. -/
inductive Fact where
  | value (x : Syntax)
  | head (xs : Syntax)
  | tail (xs : Syntax)
  | get (m k : Syntax)

/-- The same syntax, source positions and parentheses aside. -/
partial def synEq (a b : Syntax) : Bool :=
  match unparen a, unparen b with
  | .node _ k as, .node _ k' bs => k == k' && as.size == bs.size && (as.zip bs).all fun (a, b) => synEq a b
  | .atom _ v, .atom _ v' => v == v'
  | .ident _ _ n _, .ident _ _ n' _ => n == n'
  | .missing, .missing => true
  | _, _ => false
where
  /-- `s`, without its parentheses. -/
  unparen (s : Syntax) : Syntax :=
    if s.isOfKind ``Lean.Parser.Term.paren then unparen s[1]! else s

/-- Two reads are the same read when they are the same syntax. -/
def Fact.matches : Fact → Fact → Bool
  | .value a, .value b | .head a, .head b | .tail a, .tail b => synEq a b
  | .get m k, .get m' k' => synEq m m' && synEq k k'
  | _, _ => false

/-- Does a fact mention the variable `x`? -/
def Fact.mentions (x : Name) : Fact → Bool
  | .value a | .head a | .tail a => (collectKind identKind a).any (·.getId == x) || a.getId == x
  | .get m k => m.getId == x || (collectKind identKind k).any (·.getId == x) || k.getId == x

/-- The facts in force: what each read becomes. -/
abbrev Facts := List (Fact × Ident)

/-- The local a read becomes, if a guard established it. -/
def Facts.find? (fs : Facts) (f : Fact) : Option Ident :=
  (List.find? (fun (g, _) => g.matches f) fs).map (·.2)

/-- Substitute every read a guard established (**S9**); what is left is reported by the expression
notation. -/
partial def Facts.subst (fs : Facts) (s : Syntax) : Syntax :=
  let fact? : Option Fact :=
    if s.isOfKind ``AcSpec.valueStx then some (.value s[0]!)
    else if s.isOfKind ``AcSpec.headStx then some (.head s[0]!)
    else if s.isOfKind ``AcSpec.tailStx then some (.tail s[0]!)
    else if s.getKind == `«term__[_]» then some (.get s[0]! s[2]!)
    else none
  match fact? >>= fs.find? with
  | some v => v.raw
  | none => match s with
    | .node info k args => .node info k (args.map fs.subst)
    | _ => s

/-- `subst`, on a term. -/
def Facts.rw (fs : Facts) (t : Term) : Term := ⟨fs.subst t⟩

/-- The facts that no longer hold once `x` is assigned. -/
def Facts.forget (fs : Facts) (x : Name) : Facts := fs.filter (!·.1.mentions x)

/-! ## Building terms -/

/-- `x₁ op (x₂ op (… xₙ))`, or `base` when empty. -/
def nestR (xs : Array Term) (op : Term → Term → CommandElabM Term) (base : Term) :
    CommandElabM Term := do
  let some last := xs.back? | return base
  xs.pop.foldrM op last

/-- `(x₁, (x₂, … ()))`: a tuple of values, as `Vals` nests them. -/
def tupleOf (xs : Array Term) : CommandElabM Term := do
  xs.foldrM (fun a b => `(($a, $b))) (← `(()))

/-- A sequence of `do` elements. -/
def mkSeq (es : Array (TSyntax `doElem)) : CommandElabM (TSyntax ``doSeq) := do
  let items ← es.mapM fun e => `(doSeqItem| $e:doElem)
  `(doSeq| $items*)

/-- A fresh, hygienic local: placed at the current syntax for errors, but never shown on hover. -/
def fresh : CommandElabM Ident := withFreshMacroScope do
  return mkIdentFrom (← getRef) (Name.mkSimple s!"ac_v{← Lean.MonadQuotation.getCurrMacroScope}")

/-- `let p : τ := e`, keeping the type: a `do` block reads a `let` whose left side is a pattern as a
`match`, which forgets it, so a pattern is bound through a typed local first. -/
def letTyped (p τ e : Term) : CommandElabM (Array (TSyntax `doElem)) := do
  if p.raw.isIdent then return #[← `(doElem| let $(⟨p.raw⟩):ident : $τ := $e)]
  let v ← fresh
  return #[← `(doElem| let $v:ident : $τ := $e), ← `(doElem| let $p:term := $v)]

/-- The names a field pattern binds. -/
partial def patVars (p : Syntax) : Array Ident :=
  if p.isIdent then (if p.getId.isAnonymous then #[] else #[⟨p⟩])
  else p.getArgs.foldl (fun acc a => acc ++ patVars a) #[]

end ACLang.Elab
