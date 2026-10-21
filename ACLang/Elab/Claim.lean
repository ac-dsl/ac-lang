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
  | .group ps => do nestR (← ps.mapM (·.iface sel)) (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  | .pow _ c n => do `(AC.Interface.pow $(← c.iface sel) $(⟨n⟩))

/-- The bundle as a converter sees it. -/
partial def Comp.view (sel : Sel) : Comp → CommandElabM View
  | .leaf n t => return .sum #[(n, ← faceOfRef t sel)]
  | .group ps => return .sum (← ps.mapM fun p => return (`_part, ← p.view sel))
  | .pow .. => powUnseen

/-- The patterns selecting each component's ports, nested as the bundle is. -/
partial def Comp.pats (x : Ident) : Comp → CommandElabM (Array Term)
  | .leaf .. => return #[x]
  | .pow .. => powUnseen
  | .group ps => do
    let mut out := #[]
    for h : k in [0:ps.size] do
      for p in ← ps[k].pats x do out := out.push (← injTerm ps.size k p)
    return out

/-! ## Blocking converters -/

/-- What blocks a resource: the blocking converter, its parameters, the resource as its declaration
writes it, and the questions of its benign outside. -/
structure Blocking where
  decl : Name
  params : Array Name
  pattern : Syntax
  out : Array Question
deriving Inhabited

/-- Every blocking converter declared so far, by the resource it blocks. -/
initialize blockingExt : SimplePersistentEnvExtension (Name × Blocking) (NameMap Blocking) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, b) => m.insert n b
    addImportedFn := fun arrs => arrs.foldl (fun m a => a.foldl (fun m (n, b) =>
      m.insert n { b with pattern := forImport b.pattern }) m) {}
  }

/-- **Elaborate `blocking b (params) for E of R := …`**, or `:= skip`. -/
def elabBlocking (stx : Syntax) (skip : Bool) : CommandElabM Unit := do
  let N := stx[1]!.getId
  unless stx[4]!.getId == `E do throwErrorAt stx[4]! "a blocking converter blocks `E`"
  let r ← readRes stx[6]!
  let .leaf _ t := r | throwErrorAt stx[6]! "a blocking converter blocks one resource"
  let (c, _, _, _) ← resRef t
  let params := stx[2]!.getArgs
  let inner ← faceOfRef t .eve
  let mut outQs : Array Question := #[]
  let mut fields : Array Field := #[]
  let mut handlers : Array Handler := #[]
  unless skip do
    for it in stx[8]!.getArgs do
      match it.getKind with
      | ``AcSpec.ifaceOne | ``AcSpec.ifaceMany =>
        let f := (← readItems #[it]).faces[0]!
        unless f.name == `out do throwErrorAt it "a blocking converter's outside is `out`"
        outQs := f.questions
      | ``AcSpec.stateDef | ``AcSpec.stateDraw => fields := fields ++ (← readItems #[it]).fields
      | ``AcSpec.handler => handlers := handlers.push { stx := it }
      | _ => throwErrorAt it "a blocking converter holds its outside, state and handlers"
  let M ← model
  let held := (← outQs.mapM fun q => return #[← payloadType q.payload, ← payloadType q.answer]).flatten
  let binders := params.map (⟨·⟩) ++ (← instBinders M params held stx)
  let args := (binderNames params).map fun n => (mkIdent n : Term)
  let outer ← if skip then pure (View.sum #[]) else do
    genFace N M binders args { name := `out, questions := outQs }
    let full := (← getCurrNamespace) ++ N
    pure (.face full `out outQs (← refTo (full ++ `out) args) false)
  genConv N inner outer fields handlers stx (params := params)
  let b : Blocking :=
    { decl := (← getCurrNamespace) ++ N, params := binderNames params, pattern := t, out := outQs }
  modifyEnv (blockingExt.addEntry · (c, b))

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

/-- What blocks a bundle: its components' blocking converters side by side, and their outside. -/
partial def Comp.blocked : Comp → CommandElabM (Term × View × Term)
  | .leaf n t => do
    let (b, v) ← blockingFor t
    return (b, .sum #[(n, v)], ← v.core)
  | .group ps => do
    let bs ← ps.mapM (·.blocked)
    return (← nestR (bs.map (·.1)) (fun a b => `(AC.Converter.par $a $b)) (← `(())),
      .sum (bs.map fun b => (`_part, b.2.1)),
      ← nestR (bs.map (·.2.2)) (fun a b => `($a ⊕ᵢ $b)) (← `(())))
  | .pow _ c n => do
    let (b, v, Z) ← c.blocked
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
  let x ← fresh
  let ws ← W.pats x
  let pats := #[← `(Sum.inl $x)] ++ (← ws.mapM fun p => `(Sum.inr (Sum.inl $p))) ++
    (← ws.mapM fun p => `(Sum.inr (Sum.inr $p)))
  let rel ← relabelId (← `($E ⊕ᵢ ($HW ⊕ᵢ $EW))) (← inner.core) pats
  let world ← W.world
  return (inner, fun sim => `(AC.Converter.comp (AC.Converter.relay (AC.Relabel.rightUnitorInv $E))
    (AC.Converter.comp (AC.Converter.parR $E $world) (AC.Converter.comp (AC.Converter.relay $rel) $sim))))

/-- **The adapter**: from what blocks the components to the target's benign outside, each outside
question forwarded to the components' questions of the same tag. -/
def genAdapter (N : Name) (inner outer : View) : CommandElabM Unit := do
  let M ← model
  let (I, O) := (← inner.iface, ← outer.iface)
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
initialize claimExt : SimplePersistentEnvExtension (Name × Syntax × Syntax × ClaimKind)
    (NameMap (Syntax × Syntax × ClaimKind)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, a, b, k) => m.insert n (a, b, k)
    addImportedFn := fun arrs => arrs.foldl (fun m a => a.foldl (fun m (n, x, y, k) =>
      m.insert n (forImport x, forImport y, k)) m) {}
  }

/-! ## Assumptions -/

/-- **Elaborate `assumption a : eps := X ~[eps] Y`**. -/
def elabAssumption (stx : Syntax) : CommandElabM Unit := do
  let eps : Ident := ⟨stx[3]!⟩
  unless stx[7]!.getId == eps.getId do throwErrorAt stx[7]! "the error is named `{eps.getId}`"
  let r : Comp := .leaf `_ stx[5]!
  let world (t : Syntax) : CommandElabM Term := do
    let (c, _, _, args) ← resRef t
    refTo c args
  let (x, y) := (← world stx[5]!, ← world stx[9]!)
  let P ← `(($(← r.iface `H)) ⊕ᵢ ($(← r.iface `E)))
  emit (← `(command|
    /-- The distance between the two worlds, as the distinguisher sees it. -/
    noncomputable def $eps : AC.Err $P := fun D => AC.dist D $x $y))

/-! ## Claims -/

/-- **Elaborate `claim c : R -[ π, e ]-> T where …`**. -/
def elabClaim (stx : Syntax) : CommandElabM Unit := do
  let N := stx[1]!.getId
  let ns ← getCurrNamespace
  let M ← model
  let R ← readRes stx[3]!
  let tComp := stx[9]!
  unless tComp.isOfKind ``AcSpec.comp do throwErrorAt tComp "a claim builds one resource"
  let T : Comp := .leaf tComp[0]!.getId tComp[2]!
  -- the `where` block: the simulator and the reductions
  let simN := N ++ `sim
  let mut sim : Option (Term → CommandElabM Term) := none
  let mut reductions : Array (Name × Syntax) := #[]
  for it in stx[13]!.getArgs do
    match it.getKind with
    | ``AcSpec.simDecl | ``AcSpec.simSkip =>
      if (optGroup it[2]!).isSome then throwErrorAt it[2]! "`for X` names an honest set; nobody is \
        corrupted here"
      let skip := it.isOfKind ``AcSpec.simSkip
      let it' := if skip then #[] else (it[5]!).getArgs
      let fields := (← readItems (it'.filter fun i => i.isOfKind ``AcSpec.stateDef ||
        i.isOfKind ``AcSpec.stateDraw)).fields
      let handlers := (it'.filter (·.isOfKind ``AcSpec.handler)).map ({ stx := · })
      let eve ← T.view .eve
      let (inside, wrap) ← simInside (← eve.core) eve
        (if skip then none else (optGroup it[3]!).map (·[1]!))
      genConv simN inside (← R.view .eve) fields handlers it
      sim := some wrap
    | ``AcSpec.redDecl => reductions := reductions.push (it[1]!.getId, it)
    | ``AcSpec.idealDecl => throwErrorAt it "`ideal` names the ideal world of an honest set; nobody \
        is corrupted here"
    | _ => throwErrorAt it "unexpected item"
  let some wrap := sim | throwErrorAt stx "a claim declares its simulator"
  -- the worlds
  let ER ← R.iface `E
  let HF ← T.iface `H
  let x ← fresh
  let pats ← R.pats x
  -- the protocol, behind the relay from the pair's ports to its classical interface
  let protoC ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[5]!
  let π ← refTo protoC
  -- the simulator, behind the relay from its classical interface to the pair's
  let σ ← `(AC.Converter.comp $(← wrap (← refTo (ns ++ simN)))
      (AC.Converter.relay $(← relabelId (← (← R.view .eve).core) ER pats)))
  -- blocking: the components' side by side, adapted to the target's outside; and the target's
  let (βs, zView, Z) ← R.blocked
  let (βT, zT) ← blockingFor tComp[2]!
  genAdapter (N ++ `adapter) zView zT
  emit (← `(command|
    /-- The adapter from what blocks the assumed resources to the target's benign outside. -/
    noncomputable def $(mkIdent (N ++ `zeta)) := AC.Converter.comp (AC.Converter.relay
      $(← relabelId Z (← zView.core) pats)) $(← refTo (ns ++ N ++ `adapter))))
  let βR ← `(AC.Converter.comp $βs $(← refTo (ns ++ N ++ `zeta)))
  -- the errors
  let reduction (rn : Name) (avail : Bool) : CommandElabM Term := do
    let some (_, it) := reductions.find? (·.1 == rn)
      | throwError "the `where` block declares no reduction `{rn}`"
    let G ← readRes it[3]!
    let outer : View := .sum #[(`_honest, ← T.view .honest),
      (`_adv, ← if avail then pure zT else R.view .eve)]
    let gView : View := .sum #[(`_honest, ← G.view .honest), (`_eve, ← G.view .eve)]
    let it' := it[5]!.getArgs
    let fields := (← readItems (it'.filter fun i => i.isOfKind ``AcSpec.stateDef ||
      i.isOfKind ``AcSpec.stateDraw)).fields
    genConv (N ++ rn) gView outer fields ((it'.filter (·.isOfKind ``AcSpec.handler)).map ({ stx := · }))
      it
    let gPats ← (Comp.group #[G, G]).pats x
    let advCore ← if avail then zT.core else pure ER
    let oPats ← (Comp.group #[T, if avail then T else R]).pats x
    let _ := oPats
    `(AC.Converter.comp (AC.Converter.relay $(← relabelId (← `(($(← G.iface `H)) ⊕ᵢ ($(← G.iface `E))))
        (← gView.core) gPats))
      (AC.Converter.comp $(← refTo (ns ++ N ++ rn)) (AC.Converter.relay
        $(← relabelId (← outer.core) (← `($HF ⊕ᵢ $advCore))
          (← (Comp.group #[T, if avail then T else R]).pats x)))))
  let err (e : Syntax) (avail : Bool) : CommandElabM Term := do
    match e.getKind with
    | ``AcSpec.errZero => `(fun _ => (0 : ℝ))
    | ``AcSpec.errConst => `(fun _ => ($(⟨e[1]!⟩) : ℝ))
    | ``AcSpec.errVia =>
      let ρ ← reduction e[2]!.getId avail
      let eps ← refTo (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo e[0]!)
      `(fun D => $eps (AC.Converter.comp $ρ D))
    | _ => throwErrorAt e "an error is `0`, `eps via ρ`, or a number `(e)`"
  let εs ← err stx[7]! false
  let εa ← match optGroup stx[11]! with
    | some a => err a[2]! true
    | none => `(fun _ => (0 : ℝ))
  emit (← `(command|
    /-- The claim's statement: from what it assumes, the protocol constructs what it builds. -/
    noncomputable def $(mkIdent (N ++ `statement)) : Prop :=
      AC.Constructs (C := $M) $(← R.world) $π $(← T.world) $βR $βT $σ $εa $εs))
  modifyEnv (claimExt.addEntry · (ns ++ N, stx[3]!, tComp, .plain))

end ACLang.Elab
