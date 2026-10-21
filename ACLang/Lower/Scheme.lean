/-
# Schemes

`scheme S where types …; alg : …` declares a primitive's shape: its types, and its algorithms, as
section variables in the file's model `M`, explicit, so that a declaration using them takes them as
arguments and a reference in the language supplies them by name. An algorithm's type reads as it is written:

| written | is |
|---|---|
| `A → T` | a Lean function |
| `A → random T` | `A → Eff CIface.empty T`: it flips coins |
| `A → T, asking h : D => R` | `A → Eff (CIface.oracle D R) T`: it may flip coins and ask the hash |

Every type of the scheme has decidable equality and can be held by the model; the hash's range is
finite and inhabited, so that a question not asked before can be answered by a draw. `scheme S`
brings a scheme declared elsewhere into scope.

An algorithm a declaration does not use is not an unused variable: the file's linter for those is off.
-/
import ACLang.Lower.Resource

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- Every scheme declared so far, by name, with its source. -/
initialize schemeExt : SimplePersistentEnvExtension (Name × Syntax) (NameMap Syntax) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, s) => m.insert n s
    addImportedFn := fun arrs =>
      arrs.foldl (fun m a => a.foldl (fun m (n, s) => m.insert n (forImport s)) m) {}
  }

/-- A type `A₁ → … → T`, its result `T` replaced by `f T`. -/
partial def mapCod (f : Syntax → CommandElabM Syntax) (t : Syntax) : CommandElabM Syntax := do
  if t.isOfKind ``arrow then return t.setArg 2 (← mapCod f t[2]!) else f t

/-- The scheme's types and algorithms, as variables. -/
def schemeVars (stx : Syntax) : CommandElabM Unit := do
  let M ← model
  let types := stx[3]!
  let held (X : Ident) : CommandElabM (Array (TSyntax ``bracketedBinder)) := do
    return #[← `(bracketedBinderF| ($X : Type)), ← `(bracketedBinderF| [DecidableEq $X]),
      ← `(bracketedBinderF| [ACLang.CanHold $M $X])]
  let mut binders := #[]
  for X in types[1]!.getArgs do binders := binders ++ (← held ⟨X⟩)
  let hash := optGroup types[2]! |>.map fun h => ((⟨h[5]!⟩ : Ident), (⟨h[7]!⟩ : Ident))
  if let some (D, R) := hash then
    binders := binders ++ (← held D) ++ (← held R)
    binders := binders.push (← `(bracketedBinderF| [Fintype $R]))
    binders := binders.push (← `(bracketedBinderF| [Nonempty $R]))
  -- a specification need not use every algorithm of its scheme in every declaration
  emit (← `(command| set_option linter.unusedVariables false))
  emit (← `(command| variable $binders*))
  for a in stx[4]!.getArgs do
    let asking := optGroup a[3]!
    let ty ← mapCod (t := a[2]!) fun cod => do
      let (coins, T) := if cod.isOfKind ``AcSpec.randomStx then (true, cod[1]!) else (false, cod)
      match asking with
      | some h => `(ACLang.Eff (ACLang.CIface.oracle (C := $M) $(⟨h[4]!⟩) $(⟨h[6]!⟩)) $(⟨T⟩))
      | none => if coins then `(ACLang.Eff (ACLang.CIface.empty (C := $M)) $(⟨T⟩)) else pure T
    emit (← `(command| variable ($(⟨a[0]!⟩) : $(⟨ty⟩))))

/-- **Elaborate `scheme S where …`.** -/
def elabScheme (stx : Syntax) : CommandElabM Unit := do
  schemeVars stx
  modifyEnv (schemeExt.addEntry · ((← getCurrNamespace) ++ stx[1]!.getId, stx))

/-- **Elaborate `scheme S`**: the variables of a scheme declared elsewhere. -/
def elabSchemeUse (stx : Syntax) : CommandElabM Unit := do
  let n := stx[1]!.getId
  let opened := (← getOpenDecls).filterMap fun | .simple ns _ => some (ns ++ n) | _ => none
  let some src := (((← getCurrNamespace) ++ n) :: n :: opened).findSome?
      (schemeExt.getState (← getEnv)).find?
    | throwErrorAt stx[1]! "no scheme `{n}`"
  schemeVars src

end ACLang.Elab
