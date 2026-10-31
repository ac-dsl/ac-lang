/-
# Seeing what a specification means

Every declaration of the language gets a **panel** in Lean's infoview, attached to its source: put
the cursor on it, and the panel shows what the declaration amounts to — a resource's desiderata,
ports and state; a claim's arrow, its status, its errors and its simulator in the language's
notation (`ACLang.Editor.Print`) — with the Lean the elaborator generated for it folded beneath.
`#generated c` prints that Lean. With `set_option acspec.showPanels true` a panel's text is also
logged, for tests and for editors without the infoview.

**Statuses are read off the environment, never declared.** A claim is *proved by* `T` when `T` is a
theorem concluding the claim's statement; `T`'s hypotheses are what it *needs*; `sorryAx` among its
axioms makes the status *sorry*. A pipeline claim with no proof of its own is *proved* once each of
its steps is: its `c.proof` applies to theirs. A panel sees what precedes it: a claim proved
downstream of its specification shows as *open* where it is declared.
-/
import ACLang.Editor.Print
import ACLang.Elab.Pipeline
import ProofWidgets.Component.HtmlDisplay

namespace ACLang.Elab

open Lean Elab Command Meta Server ProofWidgets
open scoped ProofWidgets.Jsx

/-- Whether the text of each declaration's panel is logged. -/
register_option acspec.showPanels : Bool := {
  defValue := false
  descr := "log the text of each declaration's panel"
}

/-! ## Source -/

/-- The source text from the start of `a` to the end of `b`, as written. -/
def sourceBetween (a b : Syntax) : CommandElabM String := do
  let fm ← getFileMap
  match a.getPos?, b.getTailPos? with
  | some p, some q => return String.Pos.Raw.extract fm.source p q
  | _, _ => return a.prettyPrint.pretty

/-- Whitespace collapsed to single spaces. -/
def oneLine (s : String) : String :=
  " ".intercalate (((s.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter (!·.isEmpty))

/-- A resource's desiderata: the comment lines that open its body. -/
def desiderata (src : String) : Array String := Id.run do
  let mut out := #[]
  let mut inBody := false
  for l in src.splitOn "\n" do
    let t := l.trimAscii.toString
    if !inBody then
      if t.endsWith "where" || t.endsWith "with" then inBody := true
      continue
    if t.startsWith "--" then out := out.push (t.drop 2).trimAscii.toString
    else if !t.isEmpty then break
  return out

/-- Text with the current namespace dropped from the names in it. -/
def relText {m : Type → Type} [Monad m] [MonadResolveName m] (s : String) : m String := do
  let ns ← getCurrNamespace
  return if ns.isAnonymous then s else s.replace (toString ns ++ ".") ""

/-! ## Statuses -/

/-- Packages whose theorems never prove a specification's claims: not searched. -/
def skipRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
   `ImportGraph, `LeanSearchClient, `Cli, `AC, `ACLang, `ACHelpers]

/-- A theorem proving a claim: its name, what else it assumes, and whether it rests on `sorry`. -/
structure ProofInfo where
  /-- The theorem. -/
  thm : Name
  /-- What else it assumes. -/
  needs : Array String
  /-- Whether it rests on `sorry`. -/
  usesSorry : Bool

/-- **Every theorem in scope concluding `target`**, other than `exclude`: this file's, and those of
every imported module outside `skipRoots`. -/
def proofsOf (target exclude : Name) : MetaM (Array ProofInfo) := do
  let env ← getEnv
  let h := env.header
  let imported := (Array.range h.moduleNames.size).flatMap fun i =>
    if skipRoots.contains h.moduleNames[i]!.getRoot then #[] else h.moduleData[i]!.constNames
  let local_ := env.constants.map₂.foldl (fun acc n _ => acc.push n) #[]
  let cands := (imported ++ local_).filter fun n => n != exclude && !n.isInternal &&
    match env.find? n with
    | some (.thmInfo t) => t.type.getForallBody.getAppFn.constName? == some target
    | _ => false
  cands.mapM fun n => do
    let ci ← getConstInfo n
    let needs ← forallTelescope ci.type fun xs _ => xs.filterMapM fun x => do
      let ty ← inferType x
      if ← isProp ty then return some (toString (← ppExpr ty)) else return none
    return { thm := n, needs, usesSorry := (← collectAxioms n).contains ``sorryAx }

/-- The steps of a pipeline claim: the claims its `c.proof` assumes. -/
def stepsOf (c : Name) : MetaM (Array Name) := do
  let some ci := (← getEnv).find? (c ++ `proof) | return #[]
  forallTelescope ci.type fun xs _ => xs.filterMapM fun x => do
    let n? := (← inferType x).getAppFn.constName?
    return n?.bind fun n => if n.getString! == "statement" then some n.getPrefix else none

/-- A claim's status, and the lines that justify it. -/
partial def claimStatus (c : Name) : MetaM (String × Array String) := do
  let ps ← proofsOf (c ++ `statement) (c ++ `proof)
  let line (p : ProofInfo) : String :=
    let base := s!"{if p.usesSorry then "sorry in" else "proved by"}  {p.thm}"
    if p.needs.isEmpty then base else base ++ "   needs " ++ ", ".intercalate p.needs.toList
  if let some p := ps.find? (!·.usesSorry) then
    return ("proved", (#[p] ++ ps.filter (·.thm != p.thm)).map line)
  if !ps.isEmpty then return ("sorry", ps.map line)
  let steps ← stepsOf c
  if steps.isEmpty then return ("open", #["no theorem concluding the statement is in scope here"])
  let sts ← steps.mapM fun s => return (s, (← claimStatus s).1)
  let lines := sts.map fun (s, st) => s!"  {s}  {st}"
  if sts.all (·.2 == "proved") then return ("proved", #[s!"from its steps, by {c ++ `proof}"] ++ lines)
  return ("open", #["its steps:"] ++ lines)

/-! ## Reports -/

/-- What a panel shows: a headline, a body, sections folded beneath it, and what the declaration
generated. -/
structure Report where
  /-- The headline. -/
  title : String
  /-- The status shown beside the headline. -/
  status : String := ""
  /-- The lines of the body. -/
  body : Array String
  /-- Sections shown folded: a title, and the text. -/
  folds : Array (String × String) := #[]
  /-- The declaration the panel is for. -/
  decl : Name

/-- The Lean generated for `decl` and every declaration under it, in order. -/
def generatedFor (decl : Name) : CommandElabM (Array String) := do
  ((generatedExt.getState (← getEnv)).filter (decl.isPrefixOf ·.1)).mapM fun (_, s) => do
    try return (← liftCoreM <| PrettyPrinter.ppCommand ⟨s⟩).pretty 100
    catch _ => return s.prettyPrint.pretty

/-- What each declaration generated and made irreducible, by the declaration: what
`unseal_spec` unseals. -/
initialize sealedExt : Registry (Array Name) ← mkRegistry id

/-- The report as text. -/
def Report.text (r : Report) : String :=
  "\n".intercalate ((if r.status.isEmpty then r.title else s!"{r.title}    {r.status}") :: r.body.toList)

/-- **Attach a report's panel** to a declaration, and log its text if `acspec.showPanels`. -/
def attachPanel (stx : Syntax) (r : Report) : CommandElabM Unit := do
  if acspec.showPanels.get (← getOptions) then logInfo m!"{r.text}"
  let summary := if r.status.isEmpty then r.title else s!"{r.title} · {r.status}"
  let pre (s : String) : Html := <pre style={json% {"whiteSpace": "pre-wrap"}}>{.text s}</pre>
  let fold (title body : String) : Html :=
    <details>
      <summary className="mv2 pointer">{.text title}</summary>
      {pre body}
    </details>
  let folds := r.folds.push ("Lean", "\n\n".intercalate (← generatedFor r.decl).toList)
  let html : Html :=
    <details «open»={true}>
      <summary className="mv2 pointer">{.text summary}</summary>
      {pre ("\n".intercalate r.body.toList)}
      {.element "div" #[] (folds.map fun (t, b) => fold t b)}
    </details>
  liftCoreM <| Widget.savePanelWidgetInfo (hash HtmlDisplayPanel.javascript)
    (return json% { html: $(← rpcEncode html) }) stx

/-- Pad a column. -/
def pad (s : String) (n : Nat) : String := s.pushn ' ' (n - s.length)

/-- The full name of what a command declares. -/
def declared (stx : Syntax) : CommandElabM Name := return (← getCurrNamespace) ++ stx[1]!.getId

/-- **A claim's report**: its arrow, status, errors and simulator. -/
def claimReport (stx : Syntax) : CommandElabM Report := do
  let c ← declared stx
  -- the arrow: from what is assumed to what is built, and the adversary
  let last := ([11, 10, 9, 7].filterMap fun i => stx[i]?).find? (·.getTailPos?.isSome)
  let arrow := oneLine (← sourceBetween stx[3]! (last.getD stx[3]!))
  let (st, lines) ← liftTermElabM <| claimStatus c
  let mut body := #[s!"  {arrow}", ""]
  if let some (_, p) ← findRecorded (pipeExt.getState (← getEnv)) stx[5]! then
    body := body.push s!"  pipeline  {oneLine p.prettyPrint.pretty}"
  body := body ++ (← lines.mapM relText).map ("  " ++ ·)
  if let some (sim, ea, es) ← liftTermElabM <| claimParts c then
    let show_ (f : Format) := relText (f.pretty 200)
    body := body ++ #["", s!"  security      {← show_ es}", s!"  availability  {← show_ ea}",
      s!"  simulator     {← show_ sim}"]
  let composite := if (← liftTermElabM <| stepsOf c).isEmpty then "" else " · composite"
  return { title := s!"claim {stx[1]!.getId}", status := st ++ composite, body, decl := c }

/-- **A resource's report**: its desiderata, ports, state, and the blocking converters declared for
it so far. -/
def resourceReport (stx : Syntax) : CommandElabM Report := do
  let r ← declared stx
  let some src := (resourceExt.getState (← getEnv)).find? r
    | return { title := s!"resource {stx[1]!.getId}", body := #[], decl := r }
  let it ← readItems src[4]!.getArgs
  let ty (t : Option Term) : String := (t.map fun t => " " ++ oneLine t.raw.prettyPrint.pretty).getD ""
  let mut body := (desiderata (← sourceBetween stx stx)).map ("  " ++ ·)
  body := body ++ #["", s!"  {pad "port" 6}{pad "question" 22}answer"]
  for f in it.honest.push it.eve do
    if f.questions.isEmpty then body := body.push s!"  {pad (toString f.name) 6}(nothing)"
    for h : i in [0:f.questions.size] do
      let q := f.questions[i]
      body := body.push s!"  {pad (if i == 0 then toString f.name else "") 6}{pad
        s!"{q.tag}{ty q.payload}" 22}{q.reply}{ty q.answer}"
  let st := " · ".intercalate (it.fields.map fun f =>
    s!"{oneLine f.pat.raw.prettyPrint.pretty} : {oneLine f.type.raw.prettyPrint.pretty}").toList
  let blk := (blockingExt.getState (← getEnv)).toList.filterMap fun (k, b) =>
    if k == r then some (toString b.decl) else none
  body := body ++ #["", s!"  state       {if st.isEmpty then "(none)" else st}",
    s!"  benign      {if blk.isEmpty then "(none)" else ", ".intercalate blk}"]
  return { title := s!"resource {stx[1]!.getId}", body, decl := r }

/-- A report of the source lines of a declaration that start with one of `keys` (every line, if
none are given): for declarations whose meaning is their code. -/
def plainReport (kind : String) (keys : List String) (stx : Syntax) : CommandElabM Report := do
  let lines := ((← sourceBetween stx stx).splitOn "\n").filterMap fun l =>
    let t := l.trimAscii.toString
    if !t.isEmpty && (keys.isEmpty || keys.any (t.startsWith ·)) then some ("  " ++ t) else none
  return { title := s!"{kind} {stx[1]!.getId}", body := lines.toArray, decl := ← declared stx }

/-! ## `unseal_spec` -/

/-- **`unseal_spec N … in cmd`**: `cmd`, with everything the declarations `N …` generated
reducible again — what a proof about them computes with. -/
syntax (name := unsealSpec) "unseal_spec " (ppSpace ident)+ " in " command : command

/-- Elaborate `unseal_spec`. -/
@[command_elab unsealSpec] def elabUnsealSpec : CommandElab := fun stx => do
  let m := sealedExt.getState (← getEnv)
  let ns ← stx[1]!.getArgs.foldlM (init := #[]) fun acc id => do
    let some (_, ns) ← findRecorded m id
      | throwErrorAt id "`{id.getId}` is not a declaration of the language in scope"
    return acc ++ ns
  if ns.isEmpty then elabCommand stx[3]!; return
  let ids := ns.map fun n => mkIdent (`_root_ ++ n)
  elabCommand (← `(command| unseal $ids* in $(⟨stx[3]!⟩)))

/-! ## `#generated` -/

/-- **`#generated c`**: the Lean the language generated for `c`, and for everything under it. -/
syntax (name := generatedCmd) "#generated " ident : command

/-- Elaborate `#generated`. -/
@[command_elab generatedCmd] def elabGenerated : CommandElab := fun stx => do
  let n := stx[1]!.getId
  for c in [(← getCurrNamespace) ++ n, n] do
    let ls ← generatedFor c
    unless ls.isEmpty do
      if (← getEnv).contains c then liftTermElabM <| addConstInfo stx[1]! c
      logInfo m!"{"\n\n".intercalate ls.toList}"
      return
  throwErrorAt stx[1]! "nothing was generated for `{n}` in scope"

end ACLang.Elab
