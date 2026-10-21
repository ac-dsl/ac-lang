/-
# Classical converters, simulated: the definitions

The core proves `≈` by simulations (`AC.Converter.Hom`): a map of states commuting with every answer.
For classical converters this file reduces such a proof to an equation between Lean code.

**A classical converter, against a composite** (`Simulation.equiv`). Let `h` be a classical
handler, and `h₁`, `h₂` two more, `h₂` sitting on `h₁`. Suppose a Lean function `f` maps `h`'s state
to the pair of `h₂`'s and `h₁`'s states, and running `h` then `f` is running `h₂` with `h₁`
substituted for its questions (`Eff.interp`). Then `h` is simulated by the stack of `h₁` and `h₂`,
so the two are contextually equivalent.

**The simulation.** Read `h`'s registers, and write `f` of their values into the stack's
registers. Only the register β-law is used: a register just written holding `x`, when read, gives
`x`. That is enough because every handler reads its whole state first and writes it whole at the
end. So whenever the stack's lower converter is asked a question, its registers hold values just
written.

**Beside ports passed on** (`SimulationBeside.equiv`): the same, when the upper handler answers
only some ports and the others pass straight to the lower one.

There is no η-law: reading a register and writing it back is a measurement, not the identity, in the
quantum model. That is why the simulation runs *from* the single converter *to* the stack, and not
the other way.
-/
import ACLang.Target.Eff.Basic

import ACLang.Target.Eff.Defs
import AC.System.Converter

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [SymmetricCategory C] [Model C] [Classical C]

/-! ## Substitution, in Lean -/

/-- **Run code asking `M` with `h` answering**, from `h`'s state `s`: `h` substituted for every
question, its state threaded along. -/
def Eff.interp {I M : CIface C} {T : List (RegTy C)} {α : Type} (h : CIface.Handler I M T) :
    Eff M α → Vals T → Eff I (α × Vals T)
  | .pure a, s => pure (a, s)
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k, s => .draw X fun x => interp h (k x) s
  | .ask i q k, s => h i q s >>= fun bs => interp h (k bs.1) bs.2


/-- The constructor is the monad's `pure`. -/
@[simp] theorem Eff.pure_eq {M : CIface C} {β : Type} (b : β) : (Eff.pure b : Eff M β) = Pure.pure b := rfl

@[simp] theorem Eff.interp_pure {I M : CIface C} {T : List (RegTy C)} {α : Type}
    (h : CIface.Handler I M T) (a : α) (s : Vals T) :
    (Pure.pure a : Eff M α).interp h s = Pure.pure (a, s) :=
  rfl

/-! ## The simulation -/

variable {I M O A : CIface C} {Ts T₁ T₂ : List (RegTy C)}

/-- The stack's state, written: the upper handler's registers, then the lower one's. -/
def writePair (v : Vals T₂ × Vals T₁) : 𝟙_ C ⟶ ctx (regs T₂) ⊗ ctx (regs T₁) :=
  (λ_ _).inv ≫ (writeVals T₂ v.1 ⊗ₘ writeVals T₁ v.2)

/-- **The simulation**: read the state, and write `f` of it into the stack's. -/
def stackMap (f : Vals Ts → Vals T₂ × Vals T₁) : ctx (regs Ts) ⟶ ctx (regs T₂) ⊗ ctx (regs T₁) :=
  (readVals (P := Interface.empty (C := C)) Ts fun v => .ret (writePair (f v))).eval

/-- An answer and the stack's state, written. -/
def writeAnswer {X : Type} [CanHold C X] (r : X × (Vals T₂ × Vals T₁)) :
    𝟙_ C ⟶ reg C X ⊗ (ctx (regs T₂) ⊗ ctx (regs T₁)) :=
  (λ_ _).inv ≫ (Register.point r.1 ⊗ₘ writePair r.2)


/-- **A simulation of a classical converter by a stack**: a map `f` from the state of `h` to the
states of the upper handler `h₂` and the lower `h₁`, under which `h` and `h₂` with `h₁` substituted
start alike (`init`) and answer alike (`step`). -/
structure Simulation (h : CIface.Handler I O Ts) (i₀ : Eff (CIface.empty (C := C)) (Vals Ts))
    (h₁ : CIface.Handler I M T₁) (i₁ : Eff (CIface.empty (C := C)) (Vals T₁))
    (h₂ : CIface.Handler M O T₂) (i₂ : Eff (CIface.empty (C := C)) (Vals T₂)) where
  f : Vals Ts → Vals T₂ × Vals T₁
  init : f <$> i₀ = (do let v₁ ← i₁; let v₂ ← i₂; pure (v₂, v₁))
  step : ∀ j q v, (fun y => (y.1, f y.2)) <$> h j q v =
    (fun r => (r.1.1, (r.1.2, r.2))) <$> (h₂ j q (f v).1).interp h₁ (f v).2

/-! ## Beside ports passed on -/

/-- The left ports of a sum. -/
@[reducible] def CIface.inlRelabel (M A : CIface C) : Relabel (M.sum A).iface M.iface where
  f := Sum.inl
  hIn _ := rfl
  hOut _ := rfl

/-- **A classical converter beside ports it passes on**: the core's `parL`, between the classical
sums and the core's. -/
@[reducible] def CIface.Handler.beside (A : CIface C) (init : Eff (CIface.empty (C := C)) (Vals T₂))
    (h : CIface.Handler M O T₂) : Converter (M.sum A).iface (O.sum A).iface :=
  (Converter.relay (CIface.sumRelabel M A)).comp
    (((h.conv init).parL A.iface).comp (Converter.relay (CIface.sumRelabel' O A)))

/-- The same, as one converter: what the simulation is proved against. -/
@[reducible] def CIface.Handler.besideRaw (A : CIface C) (init : Eff (CIface.empty (C := C)) (Vals T₂))
    (h : CIface.Handler M O T₂) : Converter (M.sum A).iface (O.sum A).iface where
  State := ctx (regs T₂)
  init := (h.conv init).init
  answer
    | .inl j => (h.answer j).rename (CIface.inlRelabel M A)
    | .inr a => Prog.pass (P := (M.sum A).iface) (.inr a) _

/-- A handler's left ports. -/
@[reducible] def CIface.Handler.restrictL (h : CIface.Handler I (M.sum A) T₁) : CIface.Handler I M T₁ :=
  fun j => h (.inl j)


/-- **A simulation by a stack passing the ports `A` on**: as `Simulation`, at the ports the upper
handler answers (`left`); at the others, `h` answers as the lower handler does, leaving the upper
one's state alone (`right`). -/
structure SimulationBeside (h : CIface.Handler I (O.sum A) Ts) (i₀ : Eff (CIface.empty (C := C)) (Vals Ts))
    (h₁ : CIface.Handler I (M.sum A) T₁) (i₁ : Eff (CIface.empty (C := C)) (Vals T₁))
    (h₂ : CIface.Handler M O T₂) (i₂ : Eff (CIface.empty (C := C)) (Vals T₂)) where
  f : Vals Ts → Vals T₂ × Vals T₁
  init : f <$> i₀ = (do let v₁ ← i₁; let v₂ ← i₂; pure (v₂, v₁))
  left : ∀ j q v, (fun y => (y.1, f y.2)) <$> h (.inl j) q v =
    (fun r => (r.1.1, (r.1.2, r.2))) <$> (h₂ j q (f v).1).interp h₁.restrictL (f v).2
  right : ∀ a q v, (fun y => (y.1, f y.2)) <$> h (.inr a) q v =
    (fun r => (r.1, ((f v).1, r.2))) <$> h₁ (.inr a) q (f v).2

end ACLang
