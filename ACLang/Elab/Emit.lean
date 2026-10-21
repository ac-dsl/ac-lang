/-
# Emitting generated code

What every elaborator uses: the file's model, emitting a generated command, referring to a generated
constant, the instance arguments a declaration needs, and the small builders of generated terms —
nesting to the right, injections into nested sums, relabellings proved port by port.
-/
import ACLang.Read
import ACLang.Target.Scheme
import ACLang.Target.Pow.Basic
import ACLang.Target.Compose
import AC.Security.Adaptive

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- The model the file's specifications are written in (`model M`). -/
register_option acspec.model : String := {
  defValue := ""
  descr := "the model a specification is written in: a constant, or a variable in scope"
}

/-- The file's model, as a term. -/
def model : CommandElabM Term := do
  let m := acspec.model.get (← getOptions)
  if m.isEmpty then throwError "no model: say `model M` before the first specification"
  return mkIdent m.toName

/-- Print every generated command. -/
register_option acspec.debug : Bool := {
  defValue := false
  descr := "print the commands a specification generates"
}

/-- The resources declared so far that hold quantum data: their faces are hybrid. -/
initialize quantumExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun arrs => arrs.foldl (fun s a => a.foldl (fun s n => s.insert n) s) {}
  }

/-- Emit a generated command. -/
def emit (cmd : TSyntax `command) : CommandElabM Unit := do
  if acspec.debug.get (← getOptions) then logInfo m!"{cmd}"
  elabCommand cmd

/-- A reference to a generated constant: applied to the section variables it took as explicit
arguments (Lean does not apply them for us), then to `args`. -/
def refTo (c : Name) (args : Array Term := #[]) : CommandElabM Term := do
  let secVars ← runTermElabM fun vars => vars.mapM fun v => v.fvarId!.getUserName
  let info ← getConstInfo c
  let taken ← liftTermElabM <| Meta.forallTelescope info.type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      unless d.binderInfo.isExplicit do continue
      if secVars.contains d.userName then out := out.push d.userName else break
    return out
  `($(mkIdent (`_root_ ++ c)) $(taken.map (mkIdent ·))* $args*)

/-- The type of a payload or an answer: `Unit` when there is none. -/
def payloadType (t : Option Term) : CommandElabM Term := do
  match t with | some t => pure t | none => `(Unit)

/-! ## Instance arguments, read off the declaration -/

/-- The names an explicit binder binds. -/
def binderNames (bs : Array Syntax) : Array Name :=
  bs.foldl (init := #[]) fun acc b =>
    if b.isOfKind ``explicitBinder then acc ++ b[1]!.getArgs.map (·.getId) else acc

/-- Does the term mention one of the names? -/
def mentions (ns : Array Name) (t : Syntax) : Bool :=
  (collectKind identKind t).any (ns.contains ·.getId) || (t.isIdent && ns.contains t.getId)

/-- Can the instance be found where the declaration is made, its parameters in scope? -/
def synthesizable (params : Array Syntax) (inst : Term) : CommandElabM Bool :=
  runTermElabM fun _ => do
    Term.elabBinders params fun _ => do
      let ty ← Term.elabType inst
      Term.synthesizeSyntheticMVarsNoPostponing
      return (← observing? (Meta.synthInstance ty)).isSome

/-- The instance arguments a declaration needs: `CanHold M τ` for each type it holds whose instance
the model does not already give, `Fintype`/`Nonempty` for a parameter it draws, `DecidableEq` for a
parameter used as a key. -/
def instBinders (M : Term) (params : Array Syntax) (held : Array Term) (body : Syntax) :
    CommandElabM (Array (TSyntax ``bracketedBinder)) := do
  let names := binderNames params
  let mut out : Array (TSyntax ``bracketedBinder) := #[]
  let mut done : Array Syntax := #[]
  for x in names do
    let id := mkIdent x
    let keyed := (collectKind ``app body).any fun a =>
      a[0]!.getId == `Map && (a[1]!.getArgs[0]?.any (·.getId == x))
    let listed := (collectKind ``app body).any fun a =>
      a[0]!.getId == `List && (a[1]!.getArgs[0]?.any (·.getId == x))
    let tested := !(collectKind ``AcSpec.inStx body).isEmpty ||
      !(collectKind ``AcSpec.notInStx body).isEmpty
    if keyed || (tested && listed) then
      out := out.push (← `(bracketedBinderF| [DecidableEq $id]))
    if (collectKind ``AcSpec.uniformStx body).any (·[1]!.getId == x) then
      out := out.push (← `(bracketedBinderF| [Fintype $id]))
      out := out.push (← `(bracketedBinderF| [Nonempty $id]))
  for τ in held do
    if done.any (synEq · τ) then continue
    done := done.push τ
    let inst ← `(ACLang.CanHold $M $τ)
    unless ← synthesizable (params ++ out.map (·.raw)) inst do
      out := out.push (← `(bracketedBinderF| [$inst:term]))
  return out

/-- `I₁.sum (I₂.sum …)`: faces side by side, at the classical level. -/
def sumFaces (fs : Array Term) : CommandElabM Term := do
  nestR fs (fun a b => `(ACLang.CIface.sum $a $b)) (← `(ACLang.CIface.empty))

/-- The term `Sum.inl`/`Sum.inr` nesting `t` as the `k`-th of `n` parts. -/
def injTerm (n k : Nat) (t : Term) : CommandElabM Term := do
  if n ≤ 1 then return t
  if k == 0 then `(Sum.inl $t) else `(Sum.inr $(← injTerm (n - 1) (k - 1) t))

/-- Substitute names in a term. -/
partial def substNames (m : List (Name × Syntax)) : Syntax → Syntax
  | s@(.ident _ _ n _) => (m.lookup n).getD s
  | .node info k args => .node info k (args.map (substNames m))
  | s => s

/-- A relabelling that is the identity on ports, between interfaces with the same ports: proved by
`rfl` at each of `pats`. -/
def relabelId (P Q : Term) (pats : Array Term) : CommandElabM Term := do
  let alts ← pats.mapM fun p => `(matchAltExpr| | $p => rfl)
  `(({ f := id, hIn := fun $alts:matchAlt*, hOut := fun $alts:matchAlt* } : AC.Relabel $P $Q))

/-- A relabelling's `f`, and its proofs: `rfl` at each pattern, or none at a port that does not
exist. -/
def relabelAlts (pats : Array (Term × Option Term)) (x : Ident) :
    CommandElabM (Array (TSyntax ``matchAlt) × Array (TSyntax ``matchAlt)) := do
  let mut fs := #[]
  let mut ps := #[]
  for (q, v) in pats do
    match v with
    | some v =>
      fs := fs.push (← `(matchAltExpr| | $q => $v))
      ps := ps.push (← `(matchAltExpr| | $q => rfl))
    | none =>
      fs := fs.push (← `(matchAltExpr| | $q => nomatch $x))
      ps := ps.push (← `(matchAltExpr| | $q => nomatch $x))
  return (fs, ps)

/-- A relabelling, from its patterns. -/
def relabelOf (P Q : Term) (pats : Array (Term × Option Term)) (x : Ident) : CommandElabM Term := do
  let (fs, ps) ← relabelAlts pats x
  `(({ f := fun $fs:matchAlt*, hIn := fun $ps:matchAlt*, hOut := fun $ps:matchAlt* } : AC.Relabel $P $Q))

/-- Proofs `rfl` at each pattern, as a function. -/
def rflAt (pats : Array (Term × Bool)) (x : Ident) : CommandElabM Term := do
  let alts ← pats.mapM fun (q, ok) => if ok then `(matchAltExpr| | $q => rfl)
    else `(matchAltExpr| | $q => nomatch $x)
  `(fun $alts:matchAlt*)

end ACLang.Elab
