/-
# A discharge the claim cannot use says why

`#strength` reads an assumption's bound from the theorems tagged `@[discharges a]`. A discharge
that has the right conclusion but needs something the claim does not provide, an instance, is set
aside; the bound is then owed, and the report says which discharge was set aside and what it
lacked, instead of leaving the reader to guess why a discharge in scope was not used.
-/
import ACLangTest.Lang.Editor

open AcSpec ACLang

noncomputable section

namespace ACLangTest.Editor

model ACLangTest.KlPMF

assumption other_bell : eps2 := BELL ~[eps2] BELL

claim ring_eps2 : [ bell : BELL ] -[ ring, eps2 via rho2 ]-> bell : BELL
where
  simulator sim := skip
  reduction rho2 to [ game : BELL ] :=
    on out.bell.A.Ring =>
      game.A.Ring
      reply out.bell.A.Rung
    on out.bell.B.Ring =>
      game.B.Ring
      reply out.bell.B.Rung
    on out.E.Count =>
      n <- game.E.Count
      reply out.E.Rang n

/-- A bound on `eps2`, true, but stated under an instance nothing provides. -/
@[discharges other_bell] theorem other_bell_needs [Fact False] :
    ∀ q, AC.Secure (queries.cls q) BELL (AC.Converter.id _) BELL (AC.Converter.id _)
      fun _ => (q : ℝ) / 2 ^ 128 :=
  fun q => secure_id_iff.2 fun D _ => by simp; positivity

/--
info: strength of ring_eps2
  in queries
    security      b ↦ ?f_eps2 b
    availability  b ↦ 0
    owed          ?bound_eps2 : ErrBound queries eps2 ?f_eps2
    note          discharge other_bell_needs not used: the claim provides no instance `Fact False`
-/
#guard_msgs in
#strength ring_eps2 in queries

end ACLangTest.Editor
