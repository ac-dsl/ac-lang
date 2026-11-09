/-
# Quantum code as Lean data

Classical code is `Eff`, a free monad: a handler's body is data, compiled once into the core, and what
compiled code does is proved once, by induction on the data. **Code that holds quantum data is `QCode`**:
the same idea, with the quantum values the code holds as part of its type.

`QCode P Γ Δ α` is code that starts holding the quantum values `Γ` (a list of objects, as in
`ACLang.Target.Context`), ends holding `Δ`, asks questions of `P`, and returns a classical value of `α`.
There is one constructor for each statement of a body — prepare, apply, measure, drop, rearrange,
draw, ask — and the classical values it computes with are Lean's: a continuation `X → QCode …` for
what is measured, drawn or answered.

`QCode.toProg` compiles it into the core's programs, with the context combinators; each constructor
compiles to one combinator (`toProg_op`, …), so the generated code is a short chain of constructors
with every context in its type, and a proof about it rewrites with one equation per constructor.
-/
import ACLang.Target.Registers
import ACLang.Target.Sample

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- **Quantum code**: from the quantum values `Γ` held at the start to `Δ` held at the end, asking
`P`, with a classical result in `α`. -/
inductive QCode (P : Interface C) : List C → List C → Type → Type (max u v 1)
  /-- Done, with a result. -/
  | done {Δ : List C} {α : Type} (a : α) : QCode P Δ Δ α
  /-- Draw uniformly, and continue with what was drawn. -/
  | sample {Γ Δ : List C} {α : Type} (X : Type) [Fintype X] [Nonempty X] [CanHold C X]
      (k : X → QCode P Γ Δ α) : QCode P Γ Δ α
  /-- Prepare a new quantum value at a position. -/
  | prep {Δ : List C} {α : Type} (Γ₁ Γ₂ : List C) {A : C} (p : 𝟙_ C ⟶ A)
      (k : QCode P (Γ₁ ++ᶜ A :: Γ₂) Δ α) : QCode P (Γ₁ ++ᶜ Γ₂) Δ α
  /-- Apply an operation to the quantum value at a position. -/
  | op {Δ : List C} {α : Type} (Γ₁ Γ₂ : List C) {A B : C} (f : A ⟶ B)
      (k : QCode P (Γ₁ ++ᶜ B :: Γ₂) Δ α) : QCode P (Γ₁ ++ᶜ A :: Γ₂) Δ α
  /-- Look at the register at a position, and continue with its value. -/
  | look {Δ : List C} {α : Type} (Γ₁ Γ₂ : List C) (X : Type) [CanHold C X]
      (k : X → QCode P (Γ₁ ++ᶜ Γ₂) Δ α) : QCode P (Γ₁ ++ᶜ reg C X :: Γ₂) Δ α
  /-- Discard the quantum value at a position. -/
  | drop {Δ : List C} {α : Type} (Γ₁ Γ₂ : List C) (A : C)
      (k : QCode P (Γ₁ ++ᶜ Γ₂) Δ α) : QCode P (Γ₁ ++ᶜ A :: Γ₂) Δ α
  /-- Bring the quantum value at a position to the front. -/
  | front {Δ : List C} {α : Type} (Γ₁ : List C) (A : C) (Γ₂ : List C)
      (k : QCode P (A :: (Γ₁ ++ᶜ Γ₂)) Δ α) : QCode P (Γ₁ ++ᶜ A :: Γ₂) Δ α
  /-- Join two adjacent quantum values into one object. -/
  | pair {Δ : List C} {α : Type} (Γ₁ Γ₂ : List C) (A B : C)
      (k : QCode P (Γ₁ ++ᶜ (A ⊗ B) :: Γ₂) Δ α) : QCode P (Γ₁ ++ᶜ A :: B :: Γ₂) Δ α
  /-- Rearrange the context along an isomorphism (the language does not emit it: substituting one
  program into another does, to move values and to reindex contexts). -/
  | iso {Γ Γ' Δ : List C} {α : Type} (e : ctx Γ ≅ ctx Γ') (k : QCode P Γ' Δ α) : QCode P Γ Δ α
  /-- Ask a question at a classical port, and continue with the answer. -/
  | askC {Γ Δ : List C} {α : Type} (i : P.Port) (X U : Type) [CanHold C X] [CanHold C U] (q : X)
      (eIn : P.In i ≅ reg C X) (eOut : P.Out i ≅ reg C U) (k : U → QCode P Γ Δ α) :
      QCode P Γ Δ α
  /-- Ask a question at a hybrid port: its classical part `q` fills the registers `Xs` (none when it
  is `Unit`), the quantum values `Γq` at the front go with it, and the answer's classical part comes
  back in the registers `Us`, its quantum values `Γo` in front of the rest `Γr`. -/
  | askQ {Δ : List C} {α : Type} (Γq Γr Γo : List C) (i : P.Port) (Xs Us : List (RegTy C))
      (q : Vals Xs) (eIn : P.In i ≅ ctx (regs Xs ++ᶜ Γq)) (eOut : P.Out i ≅ ctx (regs Us ++ᶜ Γo))
      (k : Vals Us → QCode P (Γo ++ᶜ Γr) Δ α) : QCode P (Γq ++ᶜ Γr) Δ α

namespace QCode

variable {P : Interface C}

/-- **Compile quantum code**, `k` being the program for what follows it. -/
def toProg {Γ Δ : List C} {α : Type} {B : C} :
    QCode P Γ Δ α → (α → Prog P (ctx Δ) B) → Prog P (ctx Γ) B
  | .done a, κ => κ a
  | @sample _ _ _ _ _ _ _ _ _ _ X _ _ _ k, κ => sampleAt X _ fun x => (k x).toProg κ
  | .prep Γ₁ Γ₂ p k, κ => .precomp (intro Γ₁ Γ₂ p) (k.toProg κ)
  | .op Γ₁ Γ₂ f k, κ => .precomp (mapAt Γ₁ Γ₂ f) (k.toProg κ)
  | @look _ _ _ _ _ _ _ _ _ Γ₁ Γ₂ X _ k, κ => caseAt X Γ₁ Γ₂ fun x => (k x).toProg κ
  | .drop Γ₁ Γ₂ A k, κ => .precomp (dropAt Γ₁ Γ₂ A) (k.toProg κ)
  | .front Γ₁ A Γ₂ k, κ => .precomp (toFront Γ₁ A Γ₂).hom (k.toProg κ)
  | .pair Γ₁ Γ₂ A B k, κ => .precomp (pairAt Γ₁ Γ₂ A B).hom (k.toProg κ)
  | .iso e k, κ => .precomp e.hom (k.toProg κ)
  | @askC _ _ _ _ _ _ _ Γ _ _ i _ U _ _ q eIn eOut k, κ =>
      .precomp (intro [] Γ (Register.point q) ≫ (eIn.inv ▷ ctx Γ))
        (callAt i Γ (.precomp (eOut.hom ▷ ctx Γ) (caseAt U [] Γ fun u => (k u).toProg κ)))
  | @askQ _ _ _ _ _ _ _ _ _ Γq Γr Γo i Xs Us q eIn eOut k, κ =>
      .precomp ((appendIso Γq Γr).hom ≫ (writeAll [] Γq Xs q ▷ ctx Γr) ≫ (eIn.inv ▷ ctx Γr))
        (callAt i Γr (.precomp ((eOut.hom ▷ ctx Γr) ≫ (assocJoin (regs Us) Γo Γr).hom)
          (readAll [] (Γo ++ᶜ Γr) Us fun u => (k u).toProg κ)))

/-- **Measure** the quantum value at a position: apply the map into a register, then look at it. -/
abbrev meas {Δ : List C} {α : Type} (Γ₁ Γ₂ : List C) {A : C} (X : Type) [CanHold C X]
    (f : A ⟶ reg C X) (k : X → QCode P (Γ₁ ++ᶜ Γ₂) Δ α) : QCode P (Γ₁ ++ᶜ A :: Γ₂) Δ α :=
  .op Γ₁ Γ₂ f (.look Γ₁ Γ₂ X k)

/-- A classical loop: run `body` on each element of `xs` in turn, threading a classical state, then
continue with `done`. -/
def forEach {Γ Δ : List C} {α X S : Type} (xs : List X) (s : S)
    (body : X → S → (S → QCode P Γ Δ α) → QCode P Γ Δ α) (done : S → QCode P Γ Δ α) :
    QCode P Γ Δ α :=
  match xs with
  | [] => done s
  | x :: xs => body x s fun s' => forEach xs s' body done

/-! ## Finishing a body

Every body ends by writing the classical fields back and preparing the answer's classical part: the
same morphism for every body of a declaration, so it is a combinator, `finish`, and a proof meets one
symbol. -/

/-- **What finishes a body**: the quantum values `qa` of the answer then the quantum fields `qf` held;
write the classical fields `Ts` holding `vs`, and prepare the answer's register holding `u`. -/
def finish (qa qf : List C) (Ts : List (RegTy C)) {U : Type} [CanHold C U] (u : U) (vs : Vals Ts) :
    ctx (qa ++ᶜ qf) ⟶ reg C U ⊗ ctx (qa ++ᶜ (regs Ts ++ᶜ qf)) :=
  writeAll qa qf Ts vs ≫ intro [] (qa ++ᶜ (regs Ts ++ᶜ qf)) (Register.point u)

/-- The same, at a hybrid port: the answer's classical part `u` written in its registers `Us` (none
when it is `Unit`), in front of its quantum values `qa`. -/
def finishH (qa qf : List C) (Ts Us : List (RegTy C)) (u : Vals Us) (vs : Vals Ts) :
    ctx (qa ++ᶜ qf) ⟶ ctx (regs Us ++ᶜ qa) ⊗ ctx (regs Ts ++ᶜ qf) :=
  writeAll qa qf Ts vs ≫ writeAll [] (qa ++ᶜ (regs Ts ++ᶜ qf)) Us u ≫
    (assocJoin (regs Us) qa (regs Ts ++ᶜ qf)).inv

/-- **Compile a body**: the code, then the closing morphism. -/
def out {P : Interface C} {Γ : List C} (qa qf : List C) (Ts : List (RegTy C)) {U : Type} [CanHold C U]
    (c : QCode P Γ (qa ++ᶜ qf) (U × Vals Ts)) : Prog P (ctx Γ) (reg C U ⊗ ctx (qa ++ᶜ (regs Ts ++ᶜ qf))) :=
  c.toProg fun r => .ret (finish qa qf Ts r.1 r.2)

/-- The same, at a hybrid port. -/
def outH {P : Interface C} {Γ : List C} (qa qf : List C) (Ts Us : List (RegTy C))
    (c : QCode P Γ (qa ++ᶜ qf) (Vals Us × Vals Ts)) :
    Prog P (ctx Γ) (ctx (regs Us ++ᶜ qa) ⊗ ctx (regs Ts ++ᶜ qf)) :=
  c.toProg fun r => .ret (finishH qa qf Ts Us r.1 r.2)

/-- **The program answering a question at a classical port**: look at the question, read the classical
fields, and run the body on their values. -/
def answerC {P : Interface C} (Q : Type) [CanHold C Q] (qf : List C) (Ts : List (RegTy C)) {B : C}
    (body : Q → Vals Ts → Prog P (ctx qf) B) : Prog P (reg C Q ⊗ ctx (regs Ts ++ᶜ qf)) B :=
  caseAt Q [] (regs Ts ++ᶜ qf) fun q => readAll [] qf Ts fun v => body q v

/-- The same at a hybrid port: the question's classical part in the registers `Qs` (none when it is
`Unit`), its quantum values `qin` after them; read like the fields. -/
def answerH {P : Interface C} (Qs : List (RegTy C)) (qin qf : List C) (Ts : List (RegTy C)) {B : C}
    (body : Vals Qs → Vals Ts → Prog P (ctx (qin ++ᶜ qf)) B) :
    Prog P (ctx (regs Qs ++ᶜ qin) ⊗ ctx (regs Ts ++ᶜ qf)) B :=
  .precomp (assocJoin (regs Qs) qin (regs Ts ++ᶜ qf)).hom
    (readAll [] (qin ++ᶜ (regs Ts ++ᶜ qf)) Qs fun q => readAll qin qf Ts fun v => body q v)

/-! ## Bind -/

/-- Code, then code that depends on its result. -/
def bind {Γ Δ Θ : List C} {α β : Type} : QCode P Γ Δ α → (α → QCode P Δ Θ β) → QCode P Γ Θ β
  | .done a, f => f a
  | @sample _ _ _ _ _ _ _ _ _ _ X _ _ _ k, f => .sample X fun x => (k x).bind f
  | .prep Γ₁ Γ₂ p k, f => .prep Γ₁ Γ₂ p (k.bind f)
  | .op Γ₁ Γ₂ g k, f => .op Γ₁ Γ₂ g (k.bind f)
  | @look _ _ _ _ _ _ _ _ _ Γ₁ Γ₂ X _ k, f => .look Γ₁ Γ₂ X fun x => (k x).bind f
  | .drop Γ₁ Γ₂ A k, f => .drop Γ₁ Γ₂ A (k.bind f)
  | .front Γ₁ A Γ₂ k, f => .front Γ₁ A Γ₂ (k.bind f)
  | .pair Γ₁ Γ₂ A B k, f => .pair Γ₁ Γ₂ A B (k.bind f)
  | .iso e k, f => .iso e (k.bind f)
  | @askC _ _ _ _ _ _ _ _ _ _ i X U _ _ q eIn eOut k, f => .askC i X U q eIn eOut fun u => (k u).bind f
  | @askQ _ _ _ _ _ _ _ _ _ Γq Γr Γo i Xs Us q eIn eOut k, f =>
      .askQ Γq Γr Γo i Xs Us q eIn eOut fun u => (k u).bind f

/-- **Compiling commutes with bind.** -/
theorem toProg_bind {Γ Δ Θ : List C} {α β : Type} {B : C} (c : QCode P Γ Δ α)
    (f : α → QCode P Δ Θ β) (κ : β → Prog P (ctx Θ) B) :
    (c.bind f).toProg κ = c.toProg fun a => (f a).toProg κ := by
  induction c with
  | done a => rfl
  | sample X k ih => simp only [bind, toProg, ih]
  | prep Γ₁ Γ₂ p k ih => simp only [bind, toProg, ih]
  | op Γ₁ Γ₂ g k ih => simp only [bind, toProg, ih]
  | look Γ₁ Γ₂ X k ih => simp only [bind, toProg, ih]
  | drop Γ₁ Γ₂ A k ih => simp only [bind, toProg, ih]
  | front Γ₁ A Γ₂ k ih => simp only [bind, toProg, ih]
  | pair Γ₁ Γ₂ A B k ih => simp only [bind, toProg, ih]
  | iso e k ih => simp only [bind, toProg, ih]
  | askC i X U q eIn eOut k ih => simp only [bind, toProg, ih]
  | askQ Γq Γr Γo i Xs Us q eIn eOut k ih => simp only [bind, toProg, ih]

end QCode

end ACLang
