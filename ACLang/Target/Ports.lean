/-
# Ports, port by port

Generated relays move ports between interfaces that agree port by port: a nested sum of classical
faces against the core's sum of their interfaces, a protocol's assumed resources regrouped by party.
`ports_rfl` proves such a statement, `∀ j, …`: it splits the port by its type — sums and ports named
by a declaration by cases, `Fin n` by `fin_cases` — and each case holds by `rfl`.
-/
import AC.System.Defs
import Mathlib.Tactic.FinCases

namespace ACLang

open Lean Meta Elab Tactic

/-- Split the port `fv` of the goal `g` into its cases. -/
partial def splitPort (g : MVarId) (fv : FVarId) : TacticM (List MVarId) := do
  let ty ← g.withContext do whnfR (← fv.getType)
  if ty.isAppOfArity ``Fin 1 then
    let n ← g.withContext do return mkIdent (← fv.getDecl).userName
    return ← Tactic.run g (evalTactic (← `(tactic| fin_cases $n:ident)))
  let subs ← g.cases fv
  subs.toList.flatMapM fun s => match s.fields with
    | #[.fvar f] => splitPort s.mvarId f
    | _ => pure [s.mvarId]

/-- Prove `∀ j, …` port by port: split `j` into its cases, then `rfl`. -/
elab (name := portsRfl) "ports_rfl" : tactic => do
  let (fv, g) ← (← getMainGoal).intro1
  for g in ← splitPort g fv do g.refl
  replaceMainGoal []

end ACLang
