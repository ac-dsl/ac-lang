/-
# Footprints: a handler acts on the fields it uses, and on nothing else

A hybrid resource's handler at a port uses some of the resource's fields: it reads classical fields, owns others
(reads them and gives them new values), and holds quantum fields. Its step acts on those alone (`actH`); every other
field stays where it is, untouched. So two steps whose uses do not conflict commute, by one theorem (ac-helpers
`actH_comm`), with no computation of either.

- **Quantum fields** are picked by a mask (`pick`), and the handler holds them beside its question (`act`); the
  question is carried past the fields it does not hold (`cross`).
- **Classical fields** are looked at where they stand, moved to the end of the state first (`toEnd`, `lookAt`): what
  happens elsewhere then stays on one side of the register, which is what the core's register laws can move past.
  The handler gets the value. A field it reads is put back as it was; a field it owns, the handler gives back as a
  new register beside its answer (`sideRegs`), and it is put back in place.
-/
import ACLang.Target.Code

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- `A` moved past `B`, with `S` behind both. -/
def cross (A B S : C) : A ⊗ (B ⊗ S) ≅ B ⊗ (A ⊗ S) :=
  (α_ A B S).symm ≪≫ whiskerRightIso (β_ A B) S ≪≫ α_ B A S

/-- The elements of a context a mask picks. -/
@[reducible] def pick : List Bool → List C → List C
  | [], _ => []
  | _ :: _, [] => []
  | true :: m, A :: Γ => A :: pick m Γ
  | false :: m, _ :: Γ => pick m Γ

/-- **`f` acting on the elements `m` picks**, its side `X` brought to them; the others untouched. -/
def act : (m : List Bool) → (Γ : List C) → {X X' : C} →
    (X ⊗ ctx (pick m Γ) ⟶ X' ⊗ ctx (pick m Γ)) → (X ⊗ ctx Γ ⟶ X' ⊗ ctx Γ)
  | [], _, X, X', f => ((ρ_ X).inv ≫ f ≫ (ρ_ X').hom) ▷ _
  | _ :: _, [], _, _, f => f
  | true :: m, A :: Γ, X, X', f =>
      (α_ X A (ctx Γ)).inv ≫ act m Γ ((α_ X A _).hom ≫ f ≫ (α_ X' A _).inv) ≫ (α_ X' A (ctx Γ)).hom
  | false :: m, A :: Γ, _, _, f => (cross _ A (ctx Γ)).hom ≫ (A ◁ act m Γ f) ≫ (cross A _ (ctx Γ)).hom

/-- `R` moved past `S` to the end, `X` in front: a look at `R` then has everything else on its left. -/
def toEnd (X R S : C) : X ⊗ (R ⊗ S) ≅ (X ⊗ S) ⊗ (R ⊗ 𝟙_ C) :=
  whiskerLeftIso X (β_ R S) ≪≫ (α_ X S R).symm ≪≫ whiskerLeftIso (X ⊗ S) (ρ_ R).symm

/-- **Look at the register in front of `S`**, from its end, and continue with `K` of its value. -/
def lookAt {V : Type} [Register C V] {X Y S : C} (K : V → (X ⊗ S ⟶ Y)) : X ⊗ (reg C V ⊗ S) ⟶ Y :=
  Register.case (toEnd X _ S).hom fun a => (ρ_ _).hom ≫ K a

/-- The register for `V` prepared holding `a`, in front of `S`. -/
abbrev ins {V : Type} [Register C V] (a : V) (S : C) : S ⟶ reg C V ⊗ S :=
  (λ_ S).inv ≫ (Register.point a ▷ S)

variable [Model C] [Classical C]

/-- How a handler uses a classical field. -/
inductive Use
  /-- not at all -/
  | none
  /-- reads it -/
  | read
  /-- reads it and gives it a new value -/
  | own

/-- The classical fields a mask owns. -/
@[reducible] def ownT : List Use → List (RegTy C) → List (RegTy C)
  | [], _ => []
  | _ :: _, [] => []
  | .own :: m, T :: Ts => T :: ownT m Ts
  | .read :: m, _ :: Ts => ownT m Ts
  | .none :: m, _ :: Ts => ownT m Ts

/-- The classical fields a mask reads. -/
@[reducible] def readT : List Use → List (RegTy C) → List (RegTy C)
  | [], _ => []
  | _ :: _, [] => []
  | .read :: m, T :: Ts => T :: readT m Ts
  | .own :: m, _ :: Ts => readT m Ts
  | .none :: m, _ :: Ts => readT m Ts

/-- `X` with the registers of `Ts` beside it, each to the right of the last. -/
@[reducible] def sideRegs : C → List (RegTy C) → C
  | X, [] => X
  | X, T :: Ts => sideRegs (X ⊗ reg C T.X) Ts

/-- **`f` acting on a hybrid state**, given the values of the classical fields `mc` reads and owns, holding the
quantum fields `mq` picks: the owned fields' new registers come back beside `f`'s answer, and go back in place. The
other fields are untouched. -/
def actH (mq : List Bool) (qf : List C) : (mc : List Use) → (Ts : List (RegTy C)) → {X X' : C} →
    (Vals (readT mc Ts) → Vals (ownT mc Ts) →
      (X ⊗ ctx (pick mq qf) ⟶ sideRegs X' (ownT mc Ts) ⊗ ctx (pick mq qf))) →
    (X ⊗ ctx (regs Ts ++ᶜ qf) ⟶ X' ⊗ ctx (regs Ts ++ᶜ qf))
  | [], [], _, _, f => act mq qf (f ⟨⟩ ⟨⟩)
  | _ :: _, [], _, _, f => act mq qf (f ⟨⟩ ⟨⟩)
  | [], T :: _, _, _, f => (cross _ _ _).hom ≫ (reg C T.X ◁ actH mq qf [] _ f) ≫ (cross _ _ _).hom
  | .none :: mc, T :: _, _, _, f => (cross _ _ _).hom ≫ (reg C T.X ◁ actH mq qf mc _ f) ≫ (cross _ _ _).hom
  | .read :: mc, _ :: _, _, X', f => lookAt fun a => actH mq qf mc _ (fun r o => f (a, r) o) ≫ (X' ◁ ins a _)
  | .own :: mc, T :: _, _, X', f =>
      lookAt fun a => actH mq qf mc _ (X' := X' ⊗ reg C T.X) (fun r o => f r (a, o)) ≫ (α_ X' _ _).hom

/-- Write the registers of `Ts` beside `X`, holding `vs`. -/
def writeSide : (X : C) → (Ts : List (RegTy C)) → Vals Ts → (X ⟶ sideRegs X Ts)
  | _, [], _ => 𝟙 _
  | X, T :: Ts, (x, vs) => (ρ_ X).inv ≫ (X ◁ Register.point x) ≫ writeSide (X ⊗ reg C T.X) Ts vs

namespace QCode

/-- **What finishes a handler on its footprint**: the answer's registers (`Us`, holding `u`) written in front of its
quantum values `qa`, the quantum fields held `qf` apart, and the owned fields (`Ts`, holding `vs`) beside the
answer. -/
def finishF (qa qf : List C) (Ts Us : List (RegTy C)) (u : Vals Us) (vs : Vals Ts) :
    ctx (qa ++ᶜ qf) ⟶ sideRegs (ctx (regs Us ++ᶜ qa)) Ts ⊗ ctx qf :=
  writeAll [] (qa ++ᶜ qf) Us u ≫ (assocJoin (regs Us) qa qf).inv ≫ (writeSide _ Ts vs ▷ ctx qf)

/-- Compile a handler's body on its footprint: the code, then `finishF`. -/
def outF {P : Interface C} {Γ : List C} (qa qf : List C) (Ts Us : List (RegTy C))
    (c : QCode P Γ (qa ++ᶜ qf) (Vals Us × Vals Ts)) :
    Prog P (ctx Γ) (sideRegs (ctx (regs Us ++ᶜ qa)) Ts ⊗ ctx qf) :=
  c.toProg fun r => .ret (finishF qa qf Ts Us r.1 r.2)

end QCode

end ACLang
