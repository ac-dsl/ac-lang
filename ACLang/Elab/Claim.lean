/-
# Blocking converters, assumptions and claims

**`blocking b for E of R := …`** is a converter from `R`'s adversarial face to its benign outside
`out`: what stands in for the adversary when nobody attacks. It is recorded under `R`, and every claim
that assumes or builds `R` uses it.

**`assumption a : eps := X ~[eps] Y`** defines `eps D` as the distance between `X` and `Y` seen by
`D`.

**`claim c : R -[ π, e ]-> T where …`** defines `c.statement : Prop`, the core's construction
statement, in the file's model:

| part | is |
|---|---|
| the real world | the assumed resources, paired as the core pairs them (`AC.Converter.pair`) |
| the protocol | `π`, seen from the pair's honest face |
| the ideal world | `T` |
| the simulator | declared in the `where` block, seen from `T`'s adversarial face |
| blocking | the components' blocking converters side by side, then an adapter to `T`'s benign outside; and `T`'s |
| errors | `0`, `(e)`, or `eps via ρ` — the assumption's error at the distinguisher with `ρ` absorbed |

Classical code asks at the ports of one classical interface, while the core pairs systems with `⊕ᵢ`;
the two are the same ports, and the relays between them (`relabelId`) are proved port by port by
`rfl`.
-/
import ACLang.Elab.Dispatch

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-! ## Bundles -/

/-- What a claim assumes: a resource, components side by side, grouped as written, or `n` copies
of a bundle side by side. -/
inductive Comp where
  | leaf (name : Name) (term : Syntax)
  | group (parts : Array Comp)
  | pow (name : Name) (base : Comp) (n : Syntax)
deriving Inhabited

/-- A component, `name : R`, components grouped, `[ … ]`, or a power, `name : [ … ] ^ n`. -/
partial def readComp (c : Syntax) : CommandElabM Comp := do
  let c := if c.getKind == choiceKind then
      (c.getArgs.find? (·.isOfKind ``AcSpec.nestedPow)).getD c[0]! else c
  if c.isOfKind ``AcSpec.nested then return .group (← c[1]!.getSepArgs.mapM readComp)
  if c.isOfKind ``AcSpec.comp then return .leaf c[0]!.getId c[2]!
  let ps ← c[3]!.getSepArgs.mapM readComp
  return .pow c[0]!.getId (if ps.size == 1 then ps[0]! else .group ps) c[6]!

/-- What a power cannot be: seen into by a converter. -/
def powUnseen {α : Type} : CommandElabM α :=
  throwError "a converter cannot see into a power `[ … ] ^ n`: a power is built by a pipeline (`c ^ n`)"

/-- A resource expression, `[ a : R, b : S ]` or one resource. -/
def readRes (r : Syntax) : CommandElabM Comp := do
  let r := if r.getKind == choiceKind then
      (r.getArgs.find? (·.isOfKind ``AcSpec.bundle)).getD r[0]! else r
  if r.isOfKind ``AcSpec.bundle then
    let ps ← r[1]!.getSepArgs.mapM readComp
    return if ps.size == 1 then ps[0]! else .group ps
  return .leaf `_ r[0]!

/-- The components, in order. -/
partial def Comp.leaves : Comp → Array (Name × Syntax)
  | .leaf n t => #[(n, t)]
  | .group ps => ps.foldl (· ++ ·.leaves) #[]
  | .pow _ c _ => c.leaves

/-- The bundle's system: its components paired, nested as written. -/
partial def Comp.world : Comp → CommandElabM Term
  | .leaf _ t => do
    let (c, _, _, args) ← resRef t
    refTo c args
  | .group ps => do nestR (← ps.mapM (·.world)) (fun a b => `(AC.Converter.pair $a $b)) (← `(()))
  | .pow _ c n => do `(AC.Converter.powS $(← c.world) $(⟨n⟩))

/-- The bundle's honest (`H`) or adversarial (`E`) interface in the core. -/
partial def Comp.iface (sel : Name) : Comp → CommandElabM Term
  | .leaf _ t => do
    let (c, _, _, args) ← resRef t
    `(($(← refTo (c ++ sel) args)).iface)
  | .group ps => do sumI (← ps.mapM (·.iface sel))
  | .pow _ c n => do `(AC.Interface.pow $(← c.iface sel) $(⟨n⟩))

/-- The bundle as a converter sees it. -/
partial def Comp.view (sel : Sel) : Comp → CommandElabM View
  | .leaf n t => return .sum #[(n, ← faceOfRef t sel)]
  | .group ps => return .sum (← ps.mapM fun p => return (`_part, ← p.view sel))
  | .pow .. => powUnseen

/-! ## Blocking converters -/

/-- What blocks a resource: the blocking converter, its parameters, the resource as its declaration
writes it, and the questions of its benign outside. -/
structure Blocking where
  /-- The blocking converter's declaration. -/
  decl : Name
  /-- Its parameters. -/
  params : Array Name
  /-- The resource it blocks, as written. -/
  pattern : Syntax
  /-- The questions of the benign outside. -/
  out : Array Question
deriving Inhabited

/-- Every blocking converter declared so far, by the resource it blocks. -/
initialize blockingExt : Registry Blocking ← mkRegistry fun b => { b with pattern := forImport b.pattern }

/-- The instances the resource `c`, referred to at `args`, was declared with, that a declaration
with parameters `params` cannot find: those its parameters need. -/
def resInstances (c : Name) (args : Array Term) (params : Array Syntax) : CommandElabM (Array Syntax) := do
  let bs := ((resBindersExt.getState (← getEnv)).find? c).getD #[]
  let sub := (binderNames bs).toList.zip (args.map (·.raw)).toList
  let names := binderNames params
  bs.foldlM (init := #[]) fun acc b => do
    unless b.isOfKind ``instBinder do return acc
    let b' := substNames sub b
    if !mentions names b'[2]! || (← synthesizable (params ++ acc) ⟨b'[2]!⟩) then return acc
    return acc.push b'

/-- **A blocking converter `N` (params) for `E` of the resource `t`**: `skip`, or its items. What
the resource needs of its arguments, it needs too. -/
def genBlocking (N : Name) (params : Array Syntax) (t : Syntax) (items : Option (Array Syntax))
    (ref : Syntax) : CommandElabM Unit := do
  let (c, _, _, args) ← resRef t
  let params := params ++ (← resInstances c args params)
  let inner ← faceOfRef t .eve
  let mut outQs : Array Question := #[]
  let mut fields : Array Field := #[]
  let mut handlers : Array Handler := #[]
  let mut helpers : Array Syntax := #[]
  for it in items.getD #[] do
    match it.getKind with
    | ``AcSpec.ifaceOne | ``AcSpec.ifaceMany =>
      let f := (← readItems #[it]).faces[0]!
      unless f.name == `out do throwErrorAt it "a blocking converter's outside is `out`"
      outQs := f.questions
    | ``AcSpec.stateDef | ``AcSpec.stateDraw => fields := fields ++ (← readItems #[it]).fields
    | ``AcSpec.handler => handlers := handlers.push { stx := it }
    | ``AcSpec.helperDecl => helpers := helpers.push it
    | _ => throwErrorAt it "a blocking converter holds its outside, state and handlers"
  let M ← model
  let held := (← outQs.mapM fun q => return #[← payloadType q.payload, ← payloadType q.answer]).flatten
  let binders := params.map (⟨·⟩) ++ (← instBinders M params held ref)
  let args := (binderNames params).map fun n => (mkIdent n : Term)
  let outer ← if items.isNone then pure (View.sum #[]) else do
    genFace N M binders { name := `out, questions := outQs }
    let full := (← getCurrNamespace) ++ N
    pure (.face full `out outQs (← refTo (full ++ `out) args) false)
  genConv N inner outer fields handlers ref (params := params) (helpers := helpers)
  let b : Blocking :=
    { decl := (← getCurrNamespace) ++ N, params := binderNames params, pattern := t, out := outQs }
  modifyEnv (blockingExt.addEntry · (c, b))

/-- **Elaborate `blocking b (params) for E of R := …`**, or `:= skip`. -/
def elabBlocking (stx : Syntax) (skip : Bool) : CommandElabM Unit := do
  unless stx[4]!.getId == `E do throwErrorAt stx[4]! "a blocking converter blocks `E`"
  let .leaf _ t ← readRes stx[6]! | throwErrorAt stx[6]! "a blocking converter blocks one resource"
  genBlocking stx[1]!.getId stx[2]!.getArgs t (if skip then none else some stx[8]!.getArgs) stx

/-- **A resource nobody attacks needs no blocking declaration**: with no adversarial face, it is
blocked by `N.skip`, which asks nothing. A `blocking` declared for it replaces it. -/
def autoBlocking (stx : Syntax) : CommandElabM Unit := do
  let it ← readResource stx
  unless it.eve.questions.isEmpty do return
  let N := stx[1]!.getId
  let params := stx[2]!.getArgs
  let args := (binderNames params).map fun n => (mkIdent n : Term)
  let t ← if args.isEmpty then pure (mkIdent N).raw else pure (← `($(mkIdent N) $args*)).raw
  genBlocking (N ++ `skip) params t none stx

/-- The blocking converter for a resource reference, at its arguments, and its benign outside. -/
def blockingFor (t : Syntax) : CommandElabM (Term × View) := do
  let (c, _, _, args) ← resRef t
  let some b := (blockingExt.getState (← getEnv)).find? c
    | throwErrorAt t "nothing blocks `{c}`: declare `blocking … for E of {c} …`"
  -- the blocking converter's parameters, read off its declaration's pattern against the arguments
  let pats := if b.pattern.isOfKind ``app then b.pattern[1]!.getArgs else #[]
  let sub := (pats.zip args).toList.filterMap fun (p, a) =>
    if p.isIdent && b.params.contains p.getId then some (p.getId, a.raw) else none
  let bargs := b.params.map fun n => (⟨(sub.lookup n).getD (mkIdent n)⟩ : Term)
  let inst (t : Term) : Term := ⟨substNames sub t⟩
  let out := b.out.map fun q =>
    { q with payload := q.payload.map inst, answer := q.answer.map inst }
  let view ← if out.isEmpty then pure (View.sum #[]) else
    pure (.face b.decl `out out (← refTo (b.decl ++ `out) bargs) false)
  return (← refTo b.decl bargs, view)

/-- What blocks a bundle: its components' blocking converters side by side, each one passed to `at`
with its component and its outside's interface, and their outside. -/
partial def Comp.blocked (at_ : Name → Syntax → Term → Term → CommandElabM Term := fun _ _ b _ => pure b) :
    Comp → CommandElabM (Term × View × Term)
  | .leaf n t => do
    let (b, v) ← blockingFor t
    let Z ← v.core
    return (← at_ n t b Z, .sum #[(n, v)], Z)
  | .group ps => do
    let bs ← ps.mapM (·.blocked at_)
    return (← parI (bs.map (·.1)),
      .sum (bs.map fun b => (`_part, b.2.1)),
      ← sumI (bs.map (·.2.2)))
  | .pow _ c n => do
    let (b, v, Z) ← c.blocked at_
    return (← `(AC.Converter.pow $b $(⟨n⟩)), v, ← `(AC.Interface.pow $Z $(⟨n⟩)))

/-- A simulator's inside: the target's adversarial face `eve`, whose interface in the core is `E`,
and the resources it `uses`, whole. It runs them itself: the term makes the simulator generated
over this inside one over `E` alone, the resources absorbed. -/
def simInside (E : Term) (eve : View) (uses : Option Syntax) :
    CommandElabM (View × (Term → CommandElabM Term)) := do
  let some u := uses | return (eve, pure)
  let W ← readRes u
  let inner : View := .sum #[(`_eve, eve), (`_uses, .sum #[(`_h, ← W.view .honest), (`_e, ← W.view .eve)])]
  let (HW, EW) := (← W.iface `H, ← W.iface `E)
  let rel ← relabelId (← `($E ⊕ᵢ ($HW ⊕ᵢ $EW))) (← inner.core)
  let world ← W.world
  return (inner, fun sim => `(AC.Converter.comp (AC.Converter.relay (AC.Relabel.rightUnitorInv $E))
    (AC.Converter.comp (AC.Converter.parR $E $world) (AC.Converter.comp (AC.Converter.relay $rel) $sim))))

/-- **The adapter**: from what blocks the components to the target's benign outside, each outside
question forwarded to the components' questions of the same tag. When each outside question is one
component's, of the same types, the adapter is a relay: it passes the question on and the answer back,
reading neither (in a quantum model, reading would measure them), and a proof sees no code in it. -/
def genAdapter (N : Name) (inner outer : View) : CommandElabM Unit := do
  let M ← model
  let (I, O) := (← inner.iface, ← outer.iface)
  let (ins, outs) := (← inner.leaves, ← outer.leaves)
  let same : Option Term → Option Term → Bool
    | none, none => true
    | some x, some y => x.raw.structEq y.raw
    | _, _ => false
  let pairs := outs.filterMap fun l => match ins.filter (·.q.tag == l.q.tag) with
    | #[m] => if same l.q.payload m.q.payload && same l.q.answer m.q.answer then some (l, m) else none
    | _ => none
  if !outs.isEmpty && pairs.size == outs.size && ins.size == outs.size then
    let alts ← pairs.mapM fun (l, m) => `(matchAltExpr| | $(l.port) => $(m.port))
    emit (← `(command|
      noncomputable def $(mkIdent N) : AC.Converter (C := $M) ($I).iface ($O).iface :=
        AC.Converter.relay (AC.Relabel.mk (fun j => match j with $alts:matchAlt*)
          (fun j => by cases j <;> rfl) (fun j => by cases j <;> rfl))))
    return
  let x ← fresh
  let mut alts : Array (TSyntax ``matchAlt) := #[]
  for l in ← outer.leaves do
    let ms := (← inner.leaves).filter (·.q.tag == l.q.tag)
    if l.q.answer.isSome && ms.size != 1 then
      throwError "the benign question `{l.q.tag}` carries data, so exactly one component must \
        answer it"
    let a ← fresh
    let mut items : Array (TSyntax `doElem) := #[]
    for m in ms do
      let q : Term ← if l.q.payload.isSome then pure x else `(())
      items := items.push (← `(doElem| let $a:ident ← ACLang.Eff.query (I := $I) $(m.port) $q))
    let ans : Term ← if l.q.answer.isSome then pure a else `(())
    items := items.push (← `(doElem| return ($ans, ())))
    let seq ← mkSeq items
    alts := alts.push (← `(matchAltExpr| | $(l.port), $x, _ => do $seq:doSeq))
  if (← outer.leaves).isEmpty then alts := alts.push (← `(matchAltExpr| | j, _, _ => nomatch j))
  emit (← `(command|
    noncomputable def $(mkIdent N) : AC.Converter (C := $M) ($I).iface ($O).iface :=
      ACLang.CIface.Handler.conv (pure ()) (Ts := []) fun j q v => match j, q, v with $alts:matchAlt*))

/-! ## Claims, recorded -/

/-- What a claim is against: nobody corrupted, CC-adaptive corruption, or a model that does not
compose (static, UC). -/
inductive ClaimKind
  | plain
  /-- Against CC-adaptive corruption, by the corruptible protocol named. -/
  | adaptive (protocol : Name)
  /-- The same, its ideal world written out (`ideal for X`): it builds no watched resource, so
  nothing follows it in sequence. -/
  | written (protocol : Name)
  | other
deriving Inhabited, BEq

/-- Every claim declared so far: what it assumes, what it builds (a component), and its kind. -/
initialize claimExt : Registry (Syntax × Syntax × ClaimKind) ←
  mkRegistry fun (x, y, k) => (forImport x, forImport y, k)

/-! ## Assumptions -/

/-- Every assumption declared so far: its error, and its two resources. -/
initialize assumptionExt : Registry (Name × Syntax × Syntax) ←
  mkRegistry fun (e, x, y) => (e, forImport x, forImport y)

/-- **Elaborate `assumption a : eps := X ~[eps] Y`**. -/
def elabAssumption (stx : Syntax) : CommandElabM Unit := do
  let eps : Ident := ⟨stx[3]!⟩
  let ns ← getCurrNamespace
  modifyEnv (assumptionExt.addEntry · (ns ++ stx[1]!.getId, (ns ++ eps.getId, stx[5]!, stx[9]!)))
  unless stx[7]!.getId == eps.getId do throwErrorAt stx[7]! "the error is named `{eps.getId}`"
  let r : Comp := .leaf `_ stx[5]!
  let (x, y) := (← r.world, ← (Comp.leaf `_ stx[9]!).world)
  let P ← `(($(← r.iface `H)) ⊕ᵢ ($(← r.iface `E)))
  emit (← `(command|
    /-- The distance between the two worlds, as the distinguisher sees it. -/
    noncomputable def $eps : AC.Err $P := fun D => AC.dist D $x $y))

/-! ## Claims -/

/-- A converter's state and handlers, from its items; `prep` rewrites each handler's body. -/
def itemsOf (its : Array Syntax) (prep : Syntax → Syntax := id) :
    CommandElabM (Array Field × Array Handler) := do
  let fields := (← readItems (its.filter fun i =>
    i.isOfKind ``AcSpec.stateDef || i.isOfKind ``AcSpec.stateDraw)).fields
  return (fields, (its.filter (·.isOfKind ``AcSpec.handler)).map fun h => { stx := h.setArg 4 (prep h[4]!) })

/-- A converter's declared helpers, from its items. -/
def helpersOf (its : Array Syntax) (prep : Syntax → Syntax := id) : Array Syntax :=
  (its.filter (·.isOfKind ``AcSpec.helperDecl)).map fun h => h.setArg 3 (prep h[3]!)

/-- **The reduction an error `eps via ρ` names**, `N.ρ`, from its declaration `it`: from the game's
faces to the claim's outside, `honest` beside `adv`, whose interface in the core is `out`. -/
def genReduction (N : Name) (it : Syntax) (honest adv : View) (out : Term)
    (prep : Syntax → Syntax := id) (params : Array Syntax := #[]) (args : Array Term := #[]) :
    CommandElabM Term := do
  let G ← readRes it[3]!
  let outer : View := .sum #[(`_honest, honest), (`_adv, adv)]
  let gView : View := .sum #[(`_honest, ← G.view .honest), (`_eve, ← G.view .eve)]
  let (fields, handlers) ← itemsOf it[5]!.getArgs prep
  let helpers := helpersOf it[5]!.getArgs prep
  genConv (N ++ it[1]!.getId) gView outer fields handlers it (params := params) (helpers := helpers)
  `(AC.Converter.comp (AC.Converter.relay
      $(← relabelId (← `(($(← G.iface `H)) ⊕ᵢ ($(← G.iface `E)))) (← gView.core)))
    (AC.Converter.comp $(← refTo ((← getCurrNamespace) ++ N ++ it[1]!.getId) args)
      (AC.Converter.relay $(← relabelId (← outer.core) out))))

/-- A claim's errors, security and availability: `0`, a number `(e)`, or an assumption's error at the
distinguisher with the reduction `red ρ avail` absorbed (`eps via ρ`). -/
def claimErrs (stx : Syntax) (red : Syntax → Bool → CommandElabM Term) : CommandElabM (Term × Term) := do
  let err (e : Syntax) (avail : Bool) : CommandElabM Term := do
    match e.getKind with
    | ``AcSpec.errZero => `(fun _ => (0 : ℝ))
    | ``AcSpec.errConst => `(fun _ => ($(⟨e[1]!⟩) : ℝ))
    | ``AcSpec.errVia =>
      let some it := stx[13]!.getArgs.find? fun i => i.isOfKind ``AcSpec.redDecl && i[1]!.getId == e[2]!.getId
        | throwErrorAt e[2]! "the `where` block declares no reduction `{e[2]!.getId}`"
      let ρ ← red it avail
      let eps ← refTo (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo e[0]!)
      `(fun D => $eps (AC.Converter.comp $ρ D))
    | _ => throwErrorAt e "an error is `0`, `eps via ρ`, or a number `(e)`"
  return (← err stx[7]! false, ← match optGroup stx[11]! with
    | some a => err a[2]! true
    | none => `(fun _ => (0 : ℝ)))

/-- **Elaborate `claim c : R -[ π, e ]-> T where …`**. -/
def elabClaim (stx : Syntax) : CommandElabM Unit := do
  let N := stx[1]!.getId
  let ns ← getCurrNamespace
  let M ← model
  let R ← readRes stx[3]!
  let tComp := stx[9]!
  unless tComp.isOfKind ``AcSpec.comp do throwErrorAt tComp "a claim builds one resource"
  let T : Comp := .leaf tComp[0]!.getId tComp[2]!
  -- the `where` block: the simulator; the reductions are read by `claimErrs`
  let mut sim : Option (Term → CommandElabM Term) := none
  for it in stx[13]!.getArgs do
    match it.getKind with
    | ``AcSpec.simDecl | ``AcSpec.simSkip =>
      if (optGroup it[2]!).isSome then throwErrorAt it[2]! "`for X` names an honest set; nobody is \
        corrupted here"
      let skip := it.isOfKind ``AcSpec.simSkip
      let (fields, handlers) ← itemsOf (if skip then #[] else it[5]!.getArgs)
      let helpers := helpersOf (if skip then #[] else it[5]!.getArgs)
      let eve ← T.view .eve
      let (inside, wrap) ← simInside (← eve.core) eve (if skip then none else (optGroup it[3]!).map (·[1]!))
      genConv (N ++ `sim) inside (← R.view .eve) fields handlers it (fill := skip) (helpers := helpers)
      sim := some wrap
    | ``AcSpec.redDecl => pure ()
    | ``AcSpec.idealDecl => throwErrorAt it "`ideal` names the ideal world of an honest set; nobody \
        is corrupted here"
    | _ => throwErrorAt it "unexpected item"
  let some wrap := sim | throwErrorAt stx "a claim declares its simulator"
  -- the worlds; the protocol and the simulator behind relays between classical and core ports
  let (ER, HF) := (← R.iface `E, ← T.iface `H)
  let π ← refTo (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[5]!)
  let σ ← `(AC.Converter.comp $(← wrap (← refTo (ns ++ N ++ `sim)))
      (AC.Converter.relay $(← relabelId (← (← R.view .eve).core) ER)))
  -- blocking: the components' side by side, adapted to the target's outside; and the target's
  let (βs, zView, Z) ← R.blocked
  let (βT, zT) ← blockingFor tComp[2]!
  genAdapter (N ++ `adapter) zView zT
  emit (← `(command|
    /-- The adapter from what blocks the assumed resources to the target's benign outside. -/
    noncomputable def $(mkIdent (N ++ `zeta)) : AC.Converter (C := $M) $Z $(← zT.core) :=
      AC.Converter.comp (AC.Converter.relay $(← relabelId Z (← zView.core)))
        $(← refTo (ns ++ N ++ `adapter))))
  let βR ← `(AC.Converter.comp $βs $(← refTo (ns ++ N ++ `zeta)))
  let (εs, εa) ← claimErrs stx fun it avail => do
    genReduction N it (← T.view .honest) (← if avail then pure zT else R.view .eve)
      (← `($HF ⊕ᵢ $(← if avail then zT.core else pure ER)))
  emit (← `(command|
    /-- The claim's statement: from what it assumes, the protocol constructs what it builds. -/
    noncomputable def $(mkIdent (N ++ `statement)) : Prop :=
      AC.Constructs (C := $M) $(← R.world) $π $(← T.world) $βR $βT $σ $εa $εs))
  modifyEnv (claimExt.addEntry · (ns ++ N, stx[3]!, tComp, .plain))

end ACLang.Elab
