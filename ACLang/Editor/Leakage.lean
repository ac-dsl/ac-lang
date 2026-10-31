/-
# What a resource's answers reveal

**`#leakage R`** reports, for each question of `R`:
- the state fields its answer's value depends on, and the rules through which it does;
- the fields the rules' guards read, which the answer reveals too, by which rule answered;
- **the questions at other ports it learns of**: those that wrote, through any chain of fields,
  what it reveals. Asking writes more than a payload: a field written by a rule records that its
  question was asked. Eve hears a bell ring though the ring carries nothing.

The report is shown folded on every resource's panel, too.

**It is a reading aid, not a theorem.** It is a syntactic dataflow pass over the rules, and it
over-approximates: a field it reports as reaching a port may reach it only in a case that cannot
occur, and two values it reports as distinct may be equal. It never rejects a file. A question whose
answer carries nothing reveals nothing, whatever its rules read. With quantum data it is weaker
still: entanglement correlates what no dataflow sees.
-/
import ACLang.Read

namespace ACLang.Elab

open Lean Elab Command

/-- Where a value comes from: a state field, or a question — that it was asked, and its payload. -/
inductive Source where
  | field (x : Name)
  | asked (face tag : Name)
deriving BEq, Inhabited

/-- A source, as written in the report. -/
def Source.text : Source → String
  | .field x => toString x
  | .asked f t => s!"{f}.{t}"

/-- Sources, without repeats. -/
abbrev Sources := Array Source

/-- `a`, and what of `b` it lacks. -/
def union (a b : Sources) : Sources := b.foldl (fun acc s => if acc.contains s then acc else acc.push s) a

/-- What a rule's body does: what its answers depend on, and what it writes, from what. -/
structure Flow where
  /-- What a variable — a local, or a field — currently depends on. -/
  env : NameMap Sources
  /-- What every write depends on besides its value: that the rule ran, and its guard held. -/
  base : Sources := #[]
  /-- What the answers depend on. -/
  value : Sources := #[]
  /-- The fields written, and from what. -/
  writes : Array (Name × Sources) := #[]

/-- What a term depends on: the variables in it. -/
def Flow.deps (fl : Flow) (t : Syntax) : Sources :=
  (collectKind identKind t).foldl (init := #[]) fun acc i =>
    match i.getId.components with
    | x :: _ => union acc ((fl.env.find? x).getD #[])
    | [] => acc

/-- Two flows after a branch: what either may have done. -/
def Flow.merge (a b : Flow) : Flow :=
  { env := b.env.foldl (fun m x s => m.insert x (union ((m.find? x).getD #[]) s)) a.env
    base := a.base, value := union a.value b.value, writes := b.writes }

/-- Assign `x`: a field's write is recorded. -/
def Flow.assign (fields : Array Name) (fl : Flow) (x : Name) (s : Sources) : Flow :=
  { fl with env := fl.env.insert x s,
            writes := if fields.contains x then fl.writes.push (x, s) else fl.writes }

/-- **The flow of a body**, under `ctl`, what decides within the rule that it runs. -/
partial def flowOf (fields : Array Name) (ctl : Sources) (fl : Flow) (ss : Array Syntax) : Flow :=
  ss.foldl (init := fl) fun fl s =>
    let bind (target : Syntax) (src : Sources) : Flow :=
      let src := union src (union ctl fl.base)
      if target.isIdent then fl.assign fields target.getId src
      -- `m[k] <-$ d`: a part of `m` is written
      else if target.getKind == `«term__[_]» && target[0]!.isIdent then
        let m := target[0]!.getId
        fl.assign fields m (union (union src (fl.deps target[2]!)) ((fl.env.find? m).getD #[]))
      else (patVars target).foldl (fun fl x => fl.assign fields x.getId src) fl
    match s.getKind with
    | ``AcSpec.sReply => match optArg s[2]! with
      | some e => { fl with value := union fl.value (union (fl.deps e) ctl) }
      | none => fl
    | ``AcSpec.sLet => bind s[1]! (fl.deps s[3]!)
    | ``AcSpec.sSample | ``AcSpec.sBind => bind s[0]! (fl.deps s[2]!)
    | ``AcSpec.sAssign => bind s[0]! (fl.deps s[2]!)
    | ``AcSpec.sWhen =>
      fl.merge (flowOf fields (union ctl (fl.deps s[1]!)) fl (bodyStmts s[3]!))
    | ``AcSpec.sFor =>
      let ctl' := union ctl (fl.deps s[3]!)
      let fl₀ := fl.assign fields s[1]!.getId ctl'
      -- twice round the loop: what one iteration writes, the next reads
      let once := fl₀.merge (flowOf fields ctl' fl₀ (bodyStmts s[5]!))
      fl.merge (once.merge (flowOf fields ctl' once (bodyStmts s[5]!)))
    | _ => fl

/-- A rule's flow, and what its guard reads. -/
def ruleFlow (fields : Array Name) (r : Rule) : Flow × Sources :=
  let asked : Sources := #[.asked r.face r.tag]
  let env₀ : NameMap Sources := fields.foldl (fun m x => m.insert x #[.field x]) {}
  let env := ((r.pat.map fun p => patVars p.raw).getD #[]).foldl (fun m x => m.insert x.getId asked) env₀
  let guard := (r.guard.map fun g => ({ env } : Flow).deps g.raw).getD #[]
  -- a write records that the question was asked, and that the guard held
  (flowOf fields #[] { env, base := union guard asked } r.body, guard)

/-- Everything `s` depends on through the state: `s`, and what wrote its fields, transitively. -/
partial def closure (writes : Array (Name × Sources)) (s : Sources) : Sources :=
  let s' := s.foldl (init := s) fun acc src => match src with
    | .field x => writes.foldl (fun acc (y, w) => if x == y then union acc w else acc) acc
    | _ => acc
  if s'.size == s.size then s else closure writes s'

/-- Names, comma-separated. -/
def joinNames (xs : Array String) : String := ", ".intercalate xs.toList

/-- **The leakage report of a resource**, from its items. -/
def leakage (it : Items) : Array String := Id.run do
  let fields := it.fields.flatMap fun f => (patVars f.pat.raw).map (·.getId)
  let flows := it.rules.map fun r => (r, ruleFlow fields r)
  let writes := flows.flatMap (·.2.1.writes)
  let fieldsOf (s : Sources) := s.filterMap fun | .field x => some (toString x) | _ => none
  let mut out : Array (String × Array String) := #[]
  for f in it.honest.push it.eve do
    for q in f.questions do
      let port := s!"{f.name}.{q.tag}"
      let rs := flows.filter fun (r, _) => r.face == f.name && r.tag == q.tag
      let value := rs.foldl (fun acc r => union acc r.2.1.value) #[]
      let guard := rs.foldl (fun acc r => union acc r.2.2) #[]
      let mut lines : Array (String × String) := #[]
      if q.answer.isSome then
        let by_ (get : Flow × Sources → Sources) : Option String :=
          let rs := rs.filter fun (_, x) => !(fieldsOf (get x)).isEmpty
          if rs.isEmpty then none else
          some s!"{joinNames (fieldsOf (rs.foldl (fun acc (_, x) => union acc (get x)) #[]))}   \
            ({joinNames (rs.map (toString ·.1.name))})"
        if let some l := by_ (·.1.value) then lines := lines.push ("reveals", l)
        if let some l := by_ (·.2) then lines := lines.push ("by guard", l)
        let others := (closure writes (union value guard)).filterMap fun
          | s@(.asked g _) => if g != f.name then some s.text else none
          | _ => none
        unless others.isEmpty do lines := lines.push ("learns of", joinNames others)
      out := out.push (port, lines.map fun (k, l) => k.pushn ' ' (11 - k.length) ++ l)
  let w := out.foldl (fun n (p, _) => max n p.length) 0 + 2
  return out.mapIdx fun i (p, ls) =>
    let ls := if ls.isEmpty then #["nothing"] else
      match (out.extract 0 i).find? (·.2 == ls) with
      | some (p', _) => #[s!"the same as {p'}"]
      | none => ls
    "\n".intercalate (ls.mapIdx fun j l => "  " ++ (if j == 0 then p else "").pushn ' ' (w - (if j == 0 then p.length else 0)) ++ l).toList

/-! ## `#leakage` -/

/-- The leakage report of the resource `r`, if it was declared in this language. -/
def leakageOf (r : Name) : CommandElabM (Option (Array String)) := do
  let some src := (resourceExt.getState (← getEnv)).find? r | return none
  return some (leakage (← readItems src[4]!.getArgs))

/-- **`#leakage R`**: what each of `R`'s answers can reveal, and of what. -/
syntax (name := leakageCmd) "#leakage " ident : command

/-- Elaborate `#leakage`. -/
@[command_elab leakageCmd] def elabLeakage : CommandElab := fun stx => do
  let r ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]!
  let some ls ← leakageOf r
    | throwErrorAt stx[1]! "`{r}` is not a resource with rules: a system's leakage is its components'"
  logInfo m!"{"\n".intercalate (s!"leakage of {stx[1]!.getId}" :: ls.toList)}"

end ACLang.Elab
