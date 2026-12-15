/-
# Views: faces as a converter sees them

A converter answers each question at its outside with code asking questions at its inside. Both faces
are trees of named parts — a bundle's components, a resource's faces, a face's questions — and a
handler `on out.wire.Read => …` or a call `x <- reg.KeyPair` names a question by any of the names on
the way to it, in order, the last being the question's tag. Where that leaves a choice, the
converter's own party decides (`converter alice at A` asks `reg`'s `A`).

A reference to a resource (`resRef`) reads its declaration; a system's faces are those its protocol
builds.
-/
import ACLang.Elab.Emit
import ACLang.Quantum.Hybrid

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-! ## Views -/

/-- A question of a face: the names on the way to it, the question, and its port. -/
structure Leaf where
  /-- The names on the way to it. -/
  path : List Name
  /-- The question. -/
  q : Question
  /-- Its port, as a term. -/
  port : Term
  /-- Whether its face is hybrid. -/
  hybrid : Bool := false
deriving Inhabited

/-- A face of a system, as a converter sees it — a **view**: a resource's face, named parts side
by side, or questions given outright (an adversary face). -/
inductive View where
  /-- Face `F` of the resource `R`, its questions' types instantiated; `iface` is `R.F args`, a
  `QIface` if `hybrid`, else a `CIface`. -/
  | face (R F : Name) (qs : Array Question) (iface : Term) (hybrid : Bool)
  /-- Named parts side by side, nested to the right. -/
  | sum (parts : Array (Name × View))
  /-- Questions given outright, and their classical interface. -/
  | raw (leaves : Array Leaf) (iface : Term)
deriving Inhabited

/-- Every question of a face. -/
partial def View.leaves : View → CommandElabM (Array Leaf)
  | .raw ls _ => pure ls
  | .face R F qs _ hybrid => qs.mapM fun q => do
      return { path := [F, q.tag], q, port := mkIdent (`_root_ ++ R ++ F ++ `Tag ++ q.tag), hybrid }
  | .sum parts => do
    let mut out := #[]
    for h : k in [0:parts.size] do
      let (n, f) := parts[k]
      for l in ← f.leaves do
        out := out.push { l with path := n :: l.path, port := ← injTerm parts.size k l.port }
    return out

/-- The classical interface of a face. -/
partial def View.iface : View → CommandElabM Term
  | .face _ _ _ i _ | .raw _ i => pure i
  | .sum parts => do sumFaces (← parts.mapM (·.2.iface))

/-- Does a face have a hybrid part? -/
partial def View.hybrid : View → Bool
  | .face _ _ _ _ h => h
  | .raw .. => false
  | .sum parts => parts.any (·.2.hybrid)

/-- The interface of the core a face stands for: its classical interface's, or, with hybrid parts,
its parts' side by side. -/
partial def View.core (v : View) : CommandElabM Term := do
  if !v.hybrid then return ← `(($(← v.iface)).iface)
  match v with
  | .face _ _ _ i _ | .raw _ i => `(($i).iface)
  | .sum parts => do
      let M ← model
      nestR (← parts.mapM (·.2.core)) (fun a b => `($a ⊕ᵢ $b)) (← `(AC.Interface.empty (C := $M)))

/-- The hybrid interface (`QIface M`) of a view: classical leaves lift via `QIface.ofCIface`,
hybrid leaves stay as their `QIface`, and sums compose via `QIface.sum`. -/
partial def View.qiface (M : Term) : View → CommandElabM Term
  | .face _ _ _ i true => pure i
  | .face _ _ _ i false | .raw _ i => `(ACLang.QIface.ofCIface (C := $M) $i)
  | .sum parts => do
    nestR (← parts.mapM (·.2.qiface M)) (fun a b => `(ACLang.QIface.sum $a $b))
      (← `(ACLang.QIface.empty (C := $M)))

/-- Does `(v.qiface M).iface` reduce definitionally to `v.core` (no sum-vs-`⊕ᵢ` relabelling needed)? -/
partial def View.isSingleFace : View → Bool
  | .face .. | .raw .. => true
  | .sum #[(_, v)] => v.isSingleFace
  | .sum _ => false

/-- Is `xs` a subsequence of `ys`? -/
def isSubseq : List Name → List Name → Bool
  | [], _ => true
  | _, [] => false
  | x :: xs, y :: ys => if x == y then isSubseq xs ys else isSubseq (x :: xs) ys

/-- The question an address names, if any. -/
def View.resolve (f : View) (ref : Syntax) (addr : List Name) (prefer : Option Name) :
    CommandElabM (Option Leaf) := do
  let some tag := addr.getLast? | return none
  let cands := (← f.leaves).filter fun l => l.q.tag == tag && isSubseq addr l.path
  if cands.size ≤ 1 then return cands[0]?
  if let some p := prefer then
    let pref := cands.filter (·.path.contains p)
    if pref.size == 1 then return pref[0]?
  throwErrorAt ref "`{addr}` could mean several questions: {cands.map (·.path)}"

/-! ## Resources, referred to -/

/-- The resource a `resource N := B with …` is declared from: its faces are `B`'s, with the same ports. -/
initialize withBaseExt : Registry Name ← mkRegistry id

/-- The resource whose ports `c`'s faces have: `c` itself unless `c` is declared `:= B with …`. -/
partial def portOwner (c : Name) : CoreM Name := do
  match (withBaseExt.getState (← getEnv)).find? c with
  | some B => portOwner B
  | none => return c

/-- Every system declared so far (`resource N := π on [ … ]`): what its protocol builds, and the
components it runs on. -/
initialize systemExt : Registry (Syntax × Array (Name × Syntax)) ←
  mkRegistry fun (t, cs) => (forImport t, cs.map fun (c, s) => (c, forImport s))

/-- A reference to a resource, `R args`: the resource, its declaration, and its arguments. A
system's faces are those its protocol builds; it takes the variables in scope, not arguments. -/
partial def resRef (t : Syntax) : CommandElabM (Name × Items × Array Syntax × Array Term) := do
  let (head, args) := if t.isOfKind ``app then (t[0]!, t[1]!.getArgs) else (t, #[])
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo head
  if let some (tgt, _) := (systemExt.getState (← getEnv)).find? c then
    unless args.isEmpty do throwErrorAt t "`{c}` is a system: it takes the variables in scope"
    let (tc, tIt, _, _) ← resRef tgt
    return (c, { faces := tIt.honest.map fun f => { f with owner := f.owner <|> some tc } }, #[], #[])
  let some src := (resourceExt.getState (← getEnv)).find? c
    | throwErrorAt head "`{c}` is not a resource declared in this language"
  let params := binderNames src[2]!.getArgs
  unless params.size == args.size do
    throwErrorAt t "`{c}` takes {params.size} arguments"
  let sub := params.toList.zip args.toList
  let it ← readItems src[4]!.getArgs
  let inst (q : Question) : Question :=
    { q with payload := q.payload.map (⟨substNames sub ·⟩), answer := q.answer.map (⟨substNames sub ·⟩) }
  let hybrid := (quantumExt.getState (← getEnv)).contains c
  let faces := it.faces.map fun f => { f with questions := f.questions.map inst, hybrid }
  return (c, { it with faces }, src[2]!.getArgs, args.map (⟨·⟩))

/-- Which faces of a resource a converter sees. -/
inductive Sel | honest | eve

/-- A face `F` of the resource `c`, as a view: its ports are its owner's `F.Tag`. -/
def faceView (c : Name) (f : Face) (args : Array Term) : CommandElabM View := do
  return .face (f.owner.getD (← liftCoreM (portOwner c))) f.name f.questions (← refTo (c ++ f.name) args) f.hybrid

/-- The face of the resource a reference names. A system's adversarial face `E` is its components',
side by side (`E.wire.Read`). -/
partial def faceOfRef (t : Syntax) (sel : Sel) : CommandElabM View := do
  let (c, it, _, args) ← resRef t
  match sel with
  | .eve =>
    if let some (_, comps) := (systemExt.getState (← getEnv)).find? c then
      return .sum #[(`E, .sum (← comps.mapM fun (n, t) => return (n, ← faceOfRef t .eve)))]
    faceView c it.eve args
  | .honest =>
    let hs := it.honest
    if hs.size == 1 then faceView c hs[0]! args
    else return .sum (← hs.mapM fun f => return (f.name, ← faceView c f args))

/-! ## Handlers -/

/-- A handler: its syntax, and the party whose converter declared it. -/
structure Handler where
  /-- The handler's syntax. -/
  stx : Syntax
  /-- The party whose converter declared it, if any. -/
  party : Option Name := none

/-- The questions an inside face answers, as the code asking them. -/
def askIn (inner : View) (party : Option Name) (addr : Syntax) (arg : Option Term) :
    CommandElabM (Option Term) := do
  let some l ← inner.resolve addr addr.getId.components party | return none
  let τQ ← payloadType l.q.payload
  let τA ← payloadType l.q.answer
  let I ← inner.iface
  let q : Term ← match arg with | some a => pure a | none => `(())
  `(show ACLang.Eff _ $τA from ACLang.Eff.query (I := $I) $(l.port) ($q : $τQ))

/-- The one question of the component `c` an inside face answers, as a hash: what `using c`
routes an algorithm's questions to. -/
def routeIn (inner : View) (party : Option Name) (c : Syntax) : CommandElabM (Option Term) := do
  let cands := (← inner.leaves).filter (·.path.contains c.getId)
  let mine := cands.filter fun l => party.any l.path.contains
  let cands := if mine.isEmpty then cands else mine
  let #[l] := cands | return none
  let d ← fresh
  `(fun $d:ident => ACLang.Eff.query (I := $(← inner.iface)) $(l.port) $d)

/-- Each outside question, answered by exactly one handler, which replies; and those none answers,
if `fill`. -/
def matchHandlers (outer : View) (handlers : Array Handler) (fill : Bool) (ref : Syntax) :
    CommandElabM (Array (Leaf × Handler) × Array Leaf) := do
  let mut answered : Array (Leaf × Handler) := #[]
  for h in handlers do
    unless endsInReply (bodyStmts h.stx[4]!) do throwErrorAt h.stx "a handler's body ends with `reply`"
    let addr := h.stx[1]!.getId.components
    let addr := if addr.head? == some `out then addr.tail else addr
    let some l ← outer.resolve h.stx[1]! addr h.party
      | throwErrorAt h.stx[1]! "no outside question `{h.stx[1]!.getId}`"
    if answered.any (·.1.path == l.path) then
      throwErrorAt h.stx "`{l.path}` is answered twice"
    answered := answered.push (l, h)
  let missing := (← outer.leaves).filter fun l => !answered.any (·.1.path == l.path)
  if let some l := missing[0]? then
    unless fill do throwErrorAt ref "the outside question `{l.path}` has no handler"
  return (answered, missing)

end ACLang.Elab
