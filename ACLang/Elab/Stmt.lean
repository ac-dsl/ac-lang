/-
# Bodies, as classical code

A rule's or handler's body becomes a `do` block in `Eff`, the state's fields its mutable locals:

| statement | becomes |
|---|---|
| `reply F.R e` | `return (e, state)` — it ends the body |
| `let p := e`, `x := e` | the same, `x` a field |
| `x <-$ uniform T`, `x <-$ d` | a draw: `Eff.uniform T`, or the randomised algorithm `d` |
| `x <- c.Q a`, `c.Q a` | a question asked inside (converters only) |
| `x <- alg a`, `x <- alg a using t` | an algorithm run; its hash answered from the table `t`, or by the component `t` |
| `when c : …`, `for x in xs : …` | `if`, `for` |

**S9 holds by construction.** Three guard forms establish a read, and the body below them is
generated with it substituted:

* `when x is none: … reply …` — below, `x value` is the payload;
* `when xs is empty: … reply …` — below, `xs head` and `xs tail` are its parts;
* the lazy-sampling idioms `when x is none: x <-$ d` and `when k not in m: m[k] <-$ d` — below,
  `x value` and `m[k]` are the value drawn or found.
-/
import ACLang.Read
import ACLang.Target.Scheme

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- Where a body is generated. -/
structure Ctx where
  /-- The state's fields, as mutable locals. -/
  fields : Array Ident
  /-- The state, as a tuple of the fields. -/
  state : Term
  /-- A question asked inside — `comp.Q`, applied to its payload if it has one — as the code asking
  it, if `comp.Q` names one. Converters only. -/
  ask? : Option (Syntax → Option Term → CommandElabM (Option Term)) := none
  /-- The component a `using` names, as the code asking its one question. Converters only. -/
  route? : Option (Syntax → CommandElabM (Option Term)) := none

/-- Whether `x` is a state field of the context. -/
def Ctx.isField (ctx : Ctx) (x : Syntax) : Bool := x.isIdent && ctx.fields.any (·.getId == x.getId)

/-- `comp.Q`, or `comp.Q a`: a question asked inside, if the context knows one by that name. -/
def Ctx.asCall (ctx : Ctx) (e : Syntax) : CommandElabM (Option Term) := do
  let some ask := ctx.ask? | return none
  if e.isIdent then return ← ask e none
  if e.isOfKind ``app && e[0]!.isIdent && e[1]!.getNumArgs == 1 then
    let a := (e.getArg 1).getArg 0
    return ← ask e[0]! (some ⟨a⟩)
  return none

/-- A draw: `uniform T` is the uniform draw; anything else is a randomised algorithm. -/
def drawOf (d : Term) : CommandElabM Term :=
  if d.raw.isOfKind ``AcSpec.uniformStx then `(ACLang.Eff.uniform $(⟨d.raw[1]!⟩))
  else `(ACLang.Eff.lift $d)

/-- Bind `lhs` to the result of `e`: assign it if it is a field, and forget what was established
about it. -/
def bindTo (ctx : Ctx) (facts : Facts) (lhs : Syntax) (e : Term) :
    CommandElabM (TSyntax `doElem × Facts) := do
  if ctx.isField lhs then
    return (← `(doElem| $(⟨lhs⟩):ident ← $e:term), facts.forget lhs.getId)
  return (← `(doElem| let $(⟨lhs⟩):term ← $e:term), facts)

mutual

/-- A body, as `do` elements. -/
partial def genStmts (ctx : Ctx) (facts : Facts) : List Syntax →
    CommandElabM (Array (TSyntax `doElem))
  | [] => return #[]
  | s :: rest => do
    match s.getKind with
    | ``AcSpec.sReply =>
      unless rest.isEmpty do throwErrorAt rest.head! "`reply` ends a body"
      let ans : Term ← match optArg s[2]! with
        | some a => pure (facts.rw ⟨a⟩)
        | none => `(())
      return #[← `(doElem| return ($ans, $(ctx.state)))]
    | ``AcSpec.sLet =>
      return #[← `(doElem| let $(⟨s[1]!⟩):term := $(facts.rw ⟨s[3]!⟩))] ++
        (← genStmts ctx facts rest)
    | ``AcSpec.sAssign =>
      let x : Ident := ⟨s[0]!⟩
      unless ctx.isField x do throwErrorAt x "`{x.getId}` is not a state field"
      return #[← `(doElem| $x:ident := $(facts.rw ⟨s[2]!⟩))] ++
        (← genStmts ctx (facts.forget x.getId) rest)
    | ``AcSpec.sSample =>
      if s[0]!.getKind == `«term__[_]» then
        throwErrorAt s "`m[k] <-$ d` is the lazy-sampling idiom: write it under `when k not in m:`"
      let (e, facts') ← bindTo ctx facts s[0]! (← drawOf (facts.rw ⟨s[2]!⟩))
      return #[e] ++ (← genStmts ctx facts' rest)
    | ``AcSpec.sBind =>
      let e := facts.rw ⟨s[2]!⟩
      if let some u := optGroup s[3]! then return ← genUsing ctx facts s[0]! e ⟨u[1]!⟩ rest
      let q ← match ← ctx.asCall e with
        | some q => pure q
        | none =>
          let head := if e.raw.isOfKind ``app then e.raw[0]! else e.raw
          if ctx.ask?.isSome && head.getId.components.length > 1 then
            throwErrorAt s[2]! "`{s[2]!}` is not a question asked inside: `x <- c.Q a` asks the \
              component `c` the question `Q`"
          `(ACLang.Eff.lift $e)
      let (b, facts') ← bindTo ctx facts s[0]! q
      return #[b] ++ (← genStmts ctx facts' rest)
    | ``AcSpec.sCall =>
      let arg := (optArg s[1]!).map fun a => facts.rw ⟨a⟩
      let some ask := ctx.ask?
        | throwErrorAt s "a resource asks nothing: questions are asked by converters"
      let some q ← ask s[0]! arg | throwErrorAt s[0]! "no question `{s[0]!.getId}` inside"
      return #[← `(doElem| let _ ← $q:term)] ++ (← genStmts ctx facts rest)
    | ``AcSpec.sWhen => genWhen ctx facts s rest
    | ``AcSpec.sFor =>
      let body := bodyStmts s[5]!
      if endsInReply body then throwErrorAt s "a loop body cannot reply"
      let loop ← `(doElem| for $(⟨s[1]!⟩):ident in $(facts.rw ⟨s[3]!⟩) do
        $(← mkSeq (← genStmts ctx facts body.toList)))
      return #[loop] ++ (← genStmts ctx facts rest)
    | ``AcSpec.sDrop =>
      throwErrorAt s "`drop` discards quantum data; classical data is discarded by not using it"
    | _ => throwErrorAt s "unsupported statement"

/-- `x <- alg a using t`: the algorithm's hash answered from the table field `t`, or by asking the
component `t`. -/
partial def genUsing (ctx : Ctx) (facts : Facts) (lhs : Syntax) (e : Term) (t : Ident)
    (rest : List Syntax) : CommandElabM (Array (TSyntax `doElem)) := do
  if ctx.isField t then
    let v ← fresh
    let (b, facts') ← bindTo ctx (facts.forget t.getId) lhs (← `(pure ($v).1))
    return #[← `(doElem| let $v:ident ← ACLang.Eff.lazy $e $t), ← `(doElem| $t:ident := ($v).2), b] ++
      (← genStmts ctx facts' rest)
  let some route := ctx.route? | throwErrorAt t "`using` names a table field of this resource"
  let some o ← route t | throwErrorAt t "`using` names a table field, or a component with one question"
  let (b, facts') ← bindTo ctx facts lhs (← `(ACLang.Eff.route $o $e))
  return #[b] ++ (← genStmts ctx facts' rest)

/-- `when c : …`, and the guards that establish a read. -/
partial def genWhen (ctx : Ctx) (facts : Facts) (s : Syntax) (rest : List Syntax) :
    CommandElabM (Array (TSyntax `doElem)) := do
  let c := s[1]!
  let ct ← AcSpec.condToTerm c
  let body := bodyStmts s[3]!
  if endsInReply body then
    let alt ← mkSeq (← genStmts ctx facts body.toList)
    if c.isOfKind ``AcSpec.isNoneStx then
      let v ← fresh
      let more ← mkSeq (← genStmts ctx ((.value c[0]!, v) :: facts) rest)
      return #[← `(doElem| match $(facts.rw ⟨c[0]!⟩):term with
                  | none => $alt
                  | some $v:ident => $more)]
    if c.isOfKind ``AcSpec.isEmptyStx then
      let (h, t) := (← fresh, ← fresh)
      let more ← mkSeq (← genStmts ctx ((.head c[0]!, h) :: (.tail c[0]!, t) :: facts) rest)
      return #[← `(doElem| match $(facts.rw ⟨c[0]!⟩):term with
                  | [] => $alt
                  | $h:ident :: $t:ident => $more)]
    return #[← `(doElem| if $(facts.rw ct) then $alt)] ++ (← genStmts ctx facts rest)
  -- the lazy-sampling idioms
  if let #[smp] := body then
    if smp.isOfKind ``AcSpec.sSample then
      let lhs := smp[0]!
      let d ← drawOf (facts.rw ⟨smp[2]!⟩)
      let v ← fresh
      if c.isOfKind ``AcSpec.isNoneStx && ctx.isField lhs && c[0]!.getId == lhs.getId then
        let x : Ident := ⟨lhs⟩
        return #[← `(doElem| let $v:ident ← match $x:ident with
                    | some v => pure v
                    | none => $d:term),
                 ← `(doElem| $x:ident := some $v)] ++
          (← genStmts ctx ((.value x, v) :: facts.forget x.getId) rest)
      if c.isOfKind ``AcSpec.notInStx && lhs.getKind == `«term__[_]» && ctx.isField lhs[0]! &&
          synEq lhs[0]! c[3]! && synEq lhs[2]! c[0]! then
        let m : Ident := ⟨lhs[0]!⟩
        let k := facts.rw ⟨c[0]!⟩
        return #[← `(doElem| let $v:ident ← match $m:ident $k with
                    | some v => pure v
                    | none => $d:term),
                 ← `(doElem| $m:ident := AcSpec.Map.insert $m $k $v)] ++
          (← genStmts ctx ((.get m lhs[2]!, v) :: facts.forget m.getId) rest)
  let es ← genStmts ctx facts body.toList
  return #[← `(doElem| if $(facts.rw ct) then $(← mkSeq es))] ++ (← genStmts ctx facts rest)

end

end ACLang.Elab
