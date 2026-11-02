/-
# Composing claims that hold within budgets

A step proved only against the distinguishers within a budget (`c.strength`, `∀ b, ConstructsAgainst
(M.cls b) (M.cls b) …`) composes through the core's `seq` and `par` once the classes are closed under
the absorptions they ask for: `Overhead M α t` for each absorbed converter `α`. The two combinators
take those overheads, and give the composite at the budget `b` with each step's errors at the
budgets the overheads send `b` to. Here in the trivial model, where every converter costs nothing.
-/
import ACLangTest.Lang.Pipeline

open AcSpec ACLang AC

noncomputable section

namespace ACLangTest.Protocol

variable (M : Type)

/-- The trivial cost model, on the test model. -/
abbrev triv : CostModel ACLangTest.KlPMF := CostModel.trivial

strength relay_secure in triv
strength pass_secure in triv

/-- The relay then the pass, within a budget, from the steps within budgets: the first is retargeted
by the second's adapter, as a pipeline does (`Elab/Pipeline.lean`), then sequenced. The overheads are the
trivial model's. -/
example (h₁ : relay_secure.statement M) (h₂ : pass_secure.statement M) (b : triv.Budget) :=
  constructsAgainst_seq_within (M := triv) (ta := fun b => b) (ts := fun b => b) (ts' := fun b => b)
    (overhead_trivial _) (overhead_trivial _) (overhead_trivial _)
    (fun b => constructsAgainst_retarget_within (M := triv) (t := fun b => b) pass_secure.zeta
      (overhead_trivial _) (relay_secure.strength M h₁) b)
    (pass_secure.strength M h₂) b

/-- Two relays side by side. -/
example (h₁ : relay_secure.statement M) (b : triv.Budget) :=
  constructsAgainst_par_within (M := triv) (ta₁ := fun b => b) (ta₂ := fun b => b)
    (ts₁ := fun b => b) (ts₂ := fun b => b) (overhead_trivial _) (overhead_trivial _)
    (overhead_trivial _) (overhead_trivial _)
    (relay_secure.strength M h₁) (relay_secure.strength M h₁) b

end ACLangTest.Protocol
