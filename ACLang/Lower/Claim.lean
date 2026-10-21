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
import ACLang.Lower.Converter
import ACLang.Target.Compose
import ACLang.Target.Pow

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

/-- Substitute the parties' names by the parties — their names, as strings — in a term the user
wrote. -/
partial def partyNames (ps : Array Name) : Syntax → Syntax
  | s@(.ident _ _ n _) => if ps.contains n then Syntax.mkStrLit n.toString else s
  | .node i k as => .node i k (as.map (partyNames ps))
  | s => s

/-! ## Watched resources -/

/-- A resource as a claim against adaptive corruption sees it: its faces at the corruptible parties
watched (`CIface.watched`), each seen when its party is outside the honest set `X`. A resource with
no such face is as it is. -/
structure Watched where
  /-- The system, for the honest set `X` (free in the term). -/
  world : Term
  /-- Its honest interface: the resource's, then the watched faces' corruption ports. -/
  H : Term
  /-- Its adversarial interface: the watched faces, then the resource's. -/
  E : Term
  /-- The watched faces' interface, if any. -/
  L : Option Term
  /-- Its adversarial side, as a converter sees it. -/
  eve : View
  /-- Each watched face's corruption port, by party. -/
  corrupt : Array (Name × View)
  /-- The patterns selecting the parts of its adversarial interface. -/
  epats : Array Term
  /-- The programmed reading of its watched faces, if one is actively corrupted, from `π.takeover`:
  the programs, the system, and the statement and proof that its layer is the default one with
  `π.takeover` on top. -/
  programmed : Option (Term → CommandElabM (Term × Term × Term × TSyntax `tactic)) := none
deriving Inhabited

/-- The resource `n : t`, watched at the parties `modeOf` makes corruptible (`true`: actively). -/
def watchLeaf (n : Name) (t : Syntax) (modeOf : Name → Option Bool) (uc : Bool) (x : Ident) :
    CommandElabM Watched := do
  let M ← model
  let (tc, tIt, _, tArgs) ← resRef t
  let faces := tIt.honest
  let H ← `(($(← refTo (tc ++ `H) tArgs)).iface)
  let E ← `(($(← refTo (tc ++ `E) tArgs)).iface)
  let eFace ← faceOfRef t .eve
  let world ← refTo tc tArgs
  let cIdx := (Array.range faces.size).filter fun i => (modeOf (faces[i]!.name)).isSome
  if cIdx.isEmpty then
    return { world, H, E, L := none, eve := .sum #[(n, eFace)], corrupt := #[], epats := #[x] }
  let mut κs : Array Term := #[]
  let mut κPs : Array Term := #[]
  let mut tps : Array TParty := #[]
  let mut watchViews : Array (Name × View) := #[]
  let mut watchIfaces : Array Term := #[]
  let mut corrupt : Array (Name × View) := #[]
  for h : ip in [0:faces.size] do
    let f := faces[ip]
    let TP ← refTo (tc ++ f.name) tArgs
    let some active := modeOf f.name
      | let u ← `(())
        κs := κs.push (← `(AC.Converter.id ($TP).iface)); κPs := κPs.push κs.back!
        tps := tps.push { face := TP, active := none, dflt := u, adv := u, label := u }; continue
    let tLeaves ← (← faceView tc f tArgs).leaves
    -- the watched face: the record, and the party's questions asked in its name
    let logTy ← `(List (ACLang.Event $TP))
    let leak : Question := { tag := `Leak, payload := none, reply := `Log, answer := some logTy, ref := .missing }
    let ws ← tLeaves.mapM fun l => do
      return Leaf.mk [l.q.tag] { l.q with answer := some (← `(Option $(← payloadType l.q.answer))) }
        (← `(ACLang.AdvPort.inside $(l.port))) false
    let watchI ← `(ACLang.CIface.watch $TP)
    watchViews := watchViews.push (f.name,
      .raw (#[Leaf.mk [`Leak] leak (← `(ACLang.AdvPort.leak)) false] ++ ws) watchI)
    watchIfaces := watchIfaces.push (← `(($watchI).iface))
    let corrQ : Question := { tag := `Corrupt, payload := none, reply := `Corrupted, answer := none, ref := .missing }
    corrupt := corrupt.push (f.name,
      .raw #[Leaf.mk [`Corrupt] corrQ (← `(())) false] (← `(ACLang.CIface.corruption (C := $M))))
    let mode ← if active then `(ACLang.Mode.active) else `(ACLang.Mode.passive)
    let seen ← if uc then `(false) else
      `(@decide ($(Syntax.mkStrLit f.name.toString) ∉ $(mkIdent `X)) (Classical.dec _))
    let dflt ← dfltFor TP tLeaves
    κs := κs.push (← `(ACLang.CIface.Handler.conv (pure (false, [], ()))
      (ACLang.CIface.watched $TP $mode $dflt $seen)))
    κPs := κPs.push (← if active then `(ACLang.CIface.Handler.conv (pure (false, [], none, ()))
        (ACLang.CIface.watchedProgrammed $TP $mode $dflt $seen)) else pure κs.back!)
    let label := Syntax.mkStrLit f.name.toString
    tps := tps.push { face := TP, active := some active, dflt, adv := watchI, label }
  let Wc ← nestR (← cIdx.mapM fun _ => `((ACLang.CIface.corruption (C := $M)).iface))
    (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  let L ← nestR watchIfaces (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  -- the faces split apart, each watched or passed on, regrouped: honest, corruption, watched
  let tParts ← faces.mapM fun f => do `(($(← refTo (tc ++ f.name) tArgs)).iface)
  let split ← relabelId H (← nestR tParts (fun a b => `($a ⊕ᵢ $b)) (← `(())))
    (← (Array.range faces.size).mapM fun ip => injTerm faces.size ip x)
  let (fAlts, pAlts) ← regroup faces.size cIdx x
  let par ← nestR κs (fun a b => `(AC.Converter.par $a $b)) (← `(()))
  let κ ← `(AC.Converter.comp (AC.Converter.relay $split) (AC.Converter.comp $par (AC.Converter.relay
      ({ f := fun $fAlts:matchAlt*, hIn := fun $pAlts:matchAlt*, hOut := fun $pAlts:matchAlt* } :
        AC.Relabel _ (($H ⊕ᵢ $Wc) ⊕ᵢ $L)))))
  -- the programmed reading: the active faces programmed, the programs beside the watched faces
  let programmed := if !tps.any (·.active == some true) then none else some fun takeover => do
    let M ← model
    let Pr ← programsOf M tps
    let parP ← nestR κPs (fun a b => `(AC.Converter.par $a $b)) (← `(()))
    let PP ← nestR (← tps.mapM fun p => match p.active with
        | some true => `((ACLang.CIface.sum (ACLang.CIface.sum (ACLang.CIface.sum $(p.face)
            ACLang.CIface.corruption) (ACLang.CIface.program $(p.face))) (ACLang.CIface.watch $(p.face))).iface)
        | some false => `((ACLang.CIface.sum (ACLang.CIface.sum $(p.face) ACLang.CIface.corruption)
            (ACLang.CIface.watch $(p.face))).iface)
        | none => `(($(p.face)).iface)) (fun a b => `($a ⊕ᵢ $b)) (← `(()))
    let κP ← `(AC.Converter.comp (AC.Converter.relay $split) (AC.Converter.comp $parP (AC.Converter.relay
        $(← relabelOf PP (← `(($H ⊕ᵢ $Wc) ⊕ᵢ ($Pr ⊕ᵢ $L))) (← regroupP tps x) x))))
    let world' ← `(AC.Converter.comp (AC.Converter.realWorld $world $κP)
      (AC.Converter.parR _ (AC.Converter.relay (AC.Relabel.assoc $Pr $L $E))))
    let pf ← layerProof M tps (← `(ACLang.watchedProgrammed_equiv _ _ _)) L x
    return (Pr, world', ← `($κP ≈ AC.Converter.comp $κ (AC.Converter.act $takeover $L)), pf)
  return {
    world := ← `(AC.Converter.realWorld $world $κ)
    programmed
    H := ← `($H ⊕ᵢ $Wc), E := ← `($L ⊕ᵢ $E), L := some L
    eve := .sum #[(n, .sum #[(`_watch, .sum watchViews), (`_eve, eFace)])]
    corrupt
    epats := (← (Array.range cIdx.size).mapM fun ic => do `(Sum.inl $(← injTerm cIdx.size ic x)))
      |>.push (← `(Sum.inr $x)) }

/-- A bundle, each component watched; nested as written. -/
partial def Comp.watched (modeOf : Name → Option Bool) (uc : Bool) (x : Ident) :
    Comp → CommandElabM Watched
  | .leaf n t => watchLeaf n t modeOf uc x
  | .pow .. => throwError "a power `[ … ] ^ n` is not watched: copies of a party are not parties"
  | .group ps => do
    let ws ← ps.mapM (·.watched modeOf uc x)
    let nest (f : Watched → Term) (g : Term → Term → CommandElabM Term) := do
      nestR (ws.map f) g (← `(()))
    let mut epats := #[]
    for h : k in [0:ws.size] do
      for p in ws[k].epats do epats := epats.push (← injTerm ws.size k p)
    return { world := ← nest (·.world) fun a b => `(AC.Converter.pair $a $b)
             H := ← nest (·.H) fun a b => `($a ⊕ᵢ $b), E := ← nest (·.E) fun a b => `($a ⊕ᵢ $b)
             L := none, eve := .sum (ws.map fun w => (`_part, w.eve))
             corrupt := ws.foldl (· ++ ·.corrupt) #[], epats }

/-- What blocks a bundle, its components watched: each watched face idle beside the component's
blocking converter. -/
partial def Comp.blockedW (modeOf : Name → Option Bool) (x : Ident) :
    Comp → CommandElabM (Term × View × Term)
  | .leaf n t => do
    let (b, v) ← blockingFor t
    let Z ← v.core
    let b ← match (← watchLeaf n t modeOf false x).L with
      | some L => `(AC.Converter.comp (AC.Converter.par (ACLang.idle $L) $b)
          (AC.Converter.relay (AC.Relabel.leftUnitor $Z)))
      | none => pure b
    return (b, .sum #[(n, v)], Z)
  | .pow .. => throwError "a power `[ … ] ^ n` is not watched: copies of a party are not parties"
  | .group ps => do
    let bs ← ps.mapM (·.blockedW modeOf x)
    return (← nestR (bs.map (·.1)) (fun a b => `(AC.Converter.par $a $b)) (← `(())),
      .sum (bs.map fun b => (`_part, b.2.1)),
      ← nestR (bs.map (·.2.2)) (fun a b => `($a ⊕ᵢ $b)) (← `(())))

/-- **`ideal for X := R`**: the ideal world, written out. `R`'s honest faces are the target's `t`,
with `Corrupt => Corrupted` at each corruptible party, matched by tag; its adversarial face is the
simulator's. Returns the world, relayed to the target's honest ports `H` and corruption ports; its
adversarial interface; and that face, as the simulator sees it. -/
def idealFor (it t : Syntax) (n : Name) (modeOf : Name → Option Bool) (H : Term) (x : Ident) :
    CommandElabM (Term × Term × View × Syntax) := do
  unless it[2]!.getId == `X do throwErrorAt it[2]! "the honest set is called `X`"
  let .leaf _ r ← readRes it[4]! | throwErrorAt it[4]! "the ideal world is one resource"
  let (tc, tIt, _, _) ← resRef t
  let (rc, rIt, _, rArgs) ← resRef r
  let (tf, rf) := (tIt.honest, rIt.honest)
  unless rf.size == tf.size do throwErrorAt r "`{rc}` has the faces `{tc}` has, and no others"
  let cIdx := (Array.range tf.size).filter fun i => (modeOf tf[i]!.name).isSome
  let port (c : Name) (f : Face) (tag : Name) : Term :=
    mkIdent (`_root_ ++ f.owner.getD c ++ f.name ++ `Tag ++ tag)
  let mut alts : Array (Term × Option Term) := #[]
  for h : fi in [0:tf.size] do
    let f := tf[fi]
    let some ri := rf.findIdx? (·.name == f.name) | throwErrorAt r "`{rc}` has no face `{f.name}`"
    let g := rf[ri]!
    let ic := cIdx.findIdx? (· == fi)
    let want := f.questions.map (·.tag) ++ (if ic.isSome then #[`Corrupt] else #[])
    for q in g.questions do
      unless want.contains q.tag do throwErrorAt r "`{rc}.{f.name}.{q.tag}` is not a question of \
        `{tc}.{f.name}`, nor its corruption"
    for w in want do
      unless g.questions.any (·.tag == w) do throwErrorAt r "`{rc}.{f.name}` has no question `{w}`"
    let rPort (tag : Name) : CommandElabM Term := do
      `(Sum.inl $(← injTerm rf.size ri (port rc g tag)))
    for q in f.questions do
      let p ← `(Sum.inl (Sum.inl $(← injTerm tf.size fi (port tc f q.tag))))
      alts := alts.push (p, some (← rPort q.tag))
    if let some ic := ic then
      let p ← `(Sum.inl (Sum.inr $(← injTerm cIdx.size ic (← `(())))))
      alts := alts.push (p, some (← rPort `Corrupt))
  let e ← `(Sum.inr $x)
  alts := alts.push (e, some e)
  let RE ← `(($(← refTo (rc ++ `E) rArgs)).iface)
  let rel ← relabelOf (← `(($(← refTo (rc ++ `H) rArgs)).iface ⊕ᵢ $RE)) (← `($H ⊕ᵢ $RE)) alts x
  return (← `(AC.Converter.comp $(← refTo rc rArgs) (AC.Converter.relay $rel)), RE,
    .sum #[(n, ← faceOfRef r .eve)], r)

/-- **Elaborate `claim c : R -[ π, e ]-> T against … where …`**: a construction against an
adversary model (`AC.AdvConstructs`, or `AC.UCAdaptiveConstructs` for `uc`).

* every resource is watched at the corruptible parties (`Comp.watched`): what the protocol assumes,
  in the real world, as what it builds, in the ideal world — so that one claim's ideal world is the
  next one's assumption, and claims compose as they are (HLM Lemma 3);
* the real world, for the honest set `X`, is the corruptible protocol on the watched resources
  (`AC.Converter.realWorld`);
* the simulator, for `X`, plays the parties' engines' leaks and the assumed resources' adversarial
  sides, from the target's;
* nobody attacking, the adversary faces are idle (`ACLang.idle`). -/
def elabAdvClaim (stx : Syntax) (R T : Comp) (tComp : Syntax) : CommandElabM Unit := do
  let N := stx[1]!.getId
  let ns ← getCurrNamespace
  let adv := (stx[10]!)[1]!
  let uc := adv.isOfKind ``AcSpec.advUC
  let protoC ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[5]!
  let some info := (protocolExt.getState (← getEnv)).find? protoC
    | throwErrorAt stx[5]! "`{protoC}` is not a protocol"
  if info.corrupt.isEmpty then throwErrorAt adv "`{protoC}` has no corruptible party"
  let modeOf (p : Name) : Option Bool := (info.corrupt.find? (·.1 == p)).map (·.2.1)
  let tName := tComp[0]!.getId
  let ps := (← resRef tComp[2]!).2.1.honest.map (·.name)
  let x ← fresh
  let wT ← watchLeaf tName tComp[2]! modeOf uc x
  let wR ← R.watched modeOf uc x
  -- the parties' engines: each one's leak
  let leakQ (ty : Term) : Question := { tag := `Leak, payload := none, reply := `Log, answer := some ty, ref := .missing }
  let engines ← info.corrupt.mapM fun (_, _, cn) => do
    -- a party corrupted in its own way: its own face
    if let some (_, block) := info.custom.find? (·.1 == cn) then
      let v ← customView (protoC ++ cn) block
      return ((cn, v), ← `(($(← refTo (protoC ++ cn ++ `E))).iface))
    let lI ← `(ACLang.CIface.Handler.leakOf $(← refTo (protoC ++ cn ++ `handler)))
    let u ← `(())
    let ty ← `(($lI).A $u)
    return ((cn, View.raw #[Leaf.mk [`Leak] (leakQ ty) u false] lI), ← `(($lI).iface))
  let A ← nestR (engines.map (·.2)) (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  let nc := engines.size
  let advPats ← (Array.range nc).mapM fun ic => injTerm nc ic x
  let ER ← `($A ⊕ᵢ $(wR.E))
  -- `ideal for X := …`, or the target watched
  let ov ← (stx[13]!.getArgs.find? (·.isOfKind ``AcSpec.idealDecl)).mapM fun it => do
    if uc then throwErrorAt it "a UC claim's ideal world is one for every honest set: no `ideal for X`"
    idealFor it tComp[2]! tName modeOf wT.H x
  if let (some (cn, _), none) := (info.custom[0]?, ov) then
    throwErrorAt stx "`{protoC}.{cn}` is corrupted in its own way, so what the ideal world reveals \
      is not derived: write it, `ideal for X := …`"
  let (HF, EF) := (wT.H, (ov.map (·.2.1)).getD wT.E)
  let (tEve, tPats) := match ov with
    | some (_, _, v, _) => (v, #[(x : Term)])
    | none => (wT.eve, wT.epats)
  let Xi := mkIdent `X
  let Xb : Array (TSyntax ``bracketedBinder) ←
    if uc then pure #[] else pure #[← `(bracketedBinderF| ($Xi : Set String))]
  let Xarg : Array Term := if uc then #[] else #[Xi]
  emit (← `(command|
    /-- The ideal world: the target, its faces at the corruptible parties watched. -/
    noncomputable def $(mkIdent (N ++ `ideal)) $Xb* :
        AC.Converter (C := $(← model)) AC.Interface.empty ($HF ⊕ᵢ $EF) := $((ov.map (·.1)).getD wT.world)))
  emit (← `(command|
    /-- The real world: the corruptible protocol, on the assumed resources watched. -/
    noncomputable def $(mkIdent (N ++ `real)) $Xb* :
        AC.Converter (C := $(← model)) AC.Interface.empty ($HF ⊕ᵢ $ER) :=
      AC.Converter.realWorld $(wR.world) $(← refTo (protoC ++ `corruptible))))
  -- the simulator
  let some simIt := stx[13]!.getArgs.find? fun i => i.isOfKind ``AcSpec.simDecl || i.isOfKind ``AcSpec.simSkip
    | throwErrorAt stx "a claim declares its simulator"
  let skip := simIt.isOfKind ``AcSpec.simSkip
  match optGroup simIt[2]!, uc with
  | some g, false => unless g[1]!.getId == `X do throwErrorAt g[1]! "the honest set is called `X`"
  | none, false => throwErrorAt simIt "the simulator is for an honest set: `simulator s for X := …`"
  | some g, true => throwErrorAt g "a UC simulator is one for every honest set: no `for X`"
  | none, true => pure ()
  let its := if skip then #[] else simIt[5]!.getArgs
  let fields := (← readItems (its.filter fun i => i.isOfKind ``AcSpec.stateDef ||
    i.isOfKind ``AcSpec.stateDraw)).fields
  let handlers := (its.filter (·.isOfKind ``AcSpec.handler)).map fun h =>
    ({ stx := h.setArg 4 (partyNames ps h[4]!) } : Handler)
  let outer : View := .sum #[(`_adv, .sum (engines.map (·.1))), (`_eve, wR.eve)]
  let simParams ← if uc then pure #[] else
    pure #[Xb[0]!.raw, (← `(bracketedBinderF| [DecidablePred (· ∈ $Xi)])).raw]
  let (inside, wrap) ← simInside (← tEve.core) tEve
    (if skip then none else (optGroup simIt[3]!).map (·[1]!))
  genConv (N ++ `sim) inside outer fields handlers simIt (params := simParams) (fill := skip)
  let outPats := (← advPats.mapM fun p => `(Sum.inl $p)) ++ (← wR.epats.mapM fun p => `(Sum.inr $p))
  let σ ← `(AC.Converter.comp (AC.Converter.relay $(← relabelId EF (← tEve.core)
      tPats)) (AC.Converter.comp $(← wrap (← refTo (ns ++ N ++ `sim) Xarg))
      (AC.Converter.relay $(← relabelId (← outer.core) ER outPats))))
  -- nobody attacking: the adversary faces idle; the resources blocked as in any claim
  let (βs, zView, Z) ← R.blockedW modeOf x
  let (βT, zT) ← blockingFor tComp[2]!
  let Zt ← zT.core
  genAdapter (N ++ `adapter) zView zT
  emit (← `(command|
    noncomputable def $(mkIdent (N ++ `zeta)) := AC.Converter.comp (AC.Converter.relay
      $(← relabelId Z (← zView.core) (← R.pats x))) $(← refTo (ns ++ N ++ `adapter))))
  let βR ← `(AC.Converter.comp (AC.Converter.par (ACLang.idle $A) $βs)
      (AC.Converter.comp (AC.Converter.relay (AC.Relabel.leftUnitor _)) $(← refTo (ns ++ N ++ `zeta))))
  let βF ← match ov, wT.L with
    | some (_, _, _, r), _ => do
      -- the ideal world's own blocking converter, adapted to the target's benign outside
      let (βI, zI) ← blockingFor r
      genAdapter (N ++ `adapterIdeal) zI zT
      `(AC.Converter.comp $βI $(← refTo (ns ++ N ++ `adapterIdeal)))
    | none, some L => `(AC.Converter.comp (AC.Converter.par (ACLang.idle $L) $βT)
        (AC.Converter.relay (AC.Relabel.leftUnitor $Zt)))
    | none, none => pure βT
  -- the errors: a reduction, for honest set `X`, sees what the distinguisher sees
  let reductions := stx[13]!.getArgs.filter (·.isOfKind ``AcSpec.redDecl)
  let reduction (rn : Name) (avail : Bool) : CommandElabM Term := do
    let some it := reductions.find? (·[1]!.getId == rn)
      | throwError "the `where` block declares no reduction `{rn}`"
    let G ← readRes it[3]!
    let honest : View := .sum #[(`_h, ← T.view .honest), (`_c, .sum wT.corrupt)]
    let outer : View := .sum #[(`_honest, honest),
      (`_adv, if avail then zT else .sum #[(`_a, .sum (engines.map (·.1))), (`_e, wR.eve)])]
    let gView : View := .sum #[(`_honest, ← G.view .honest), (`_eve, ← G.view .eve)]
    let it' := it[5]!.getArgs
    let fields := (← readItems (it'.filter fun i => i.isOfKind ``AcSpec.stateDef ||
      i.isOfKind ``AcSpec.stateDraw)).fields
    let handlers := (it'.filter (·.isOfKind ``AcSpec.handler)).map fun h =>
      ({ stx := h.setArg 4 (partyNames ps h[4]!) } : Handler)
    genConv (N ++ rn) gView outer fields handlers it (params := simParams)
    let nw := wT.corrupt.size
    let hPats ← (#[← `(Sum.inl $x)] ++ (← (Array.range nw).mapM fun ic => do
      `(Sum.inr $(← injTerm nw ic x)))).mapM fun p => `(Sum.inl $p)
    let aPats ← if avail then pure #[← `(Sum.inr $x)] else outPats.mapM fun p => `(Sum.inr $p)
    `(AC.Converter.comp (AC.Converter.relay $(← relabelId (← `(($(← G.iface `H)) ⊕ᵢ ($(← G.iface `E))))
        (← gView.core) (← (Comp.group #[G, G]).pats x)))
      (AC.Converter.comp $(← refTo (ns ++ N ++ rn) Xarg) (AC.Converter.relay
        $(← relabelId (← outer.core) (← `($HF ⊕ᵢ $(if avail then Zt else ER)))
          (hPats ++ aPats)))))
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
  let Zs : Term ← `(ACLang.downClosure ($(⟨partyNames ps adv[1]!⟩) : Set (Set String)))
  let ℓ ← refTo (protoC ++ `label)
  let ideal ← refTo (ns ++ N ++ `ideal) Xarg
  let real ← refTo (ns ++ N ++ `real) Xarg
  let dec (t : Term) : CommandElabM Term := `(fun $Xi => haveI := Classical.decPred (· ∈ $Xi); $t)
  let stmt ← if uc then
      `(AC.UCAdaptiveConstructs (C := $(← model)) $ℓ $Zs $real $ideal $βR $βF $σ $εa $εs)
    else
      let model ← if adv.isOfKind ``AcSpec.advStatic then `(AC.AdvModel.Static) else `(AC.AdvModel.Adaptive)
      -- a written ideal world may depend on the honest set
      let Xo : Term := if ov.isSome then Xi else ⟨mkHole .missing⟩
      `(AC.AdvConstructs (C := $(← ACLang.Elab.model)) (ER := fun _ => $ER) (EF := fun $Xo => $EF)
        ($model $ℓ $Zs) $ℓ (fun $Xi => $real) (fun $Xi => $ideal) (fun _ => $βR) (fun $Xo => $βF)
        $(← dec σ) $(← dec εa) $(← dec εs))
  emit (← `(command|
    /-- The claim's statement: against the adversary model, the protocol constructs what it builds. -/
    noncomputable def $(mkIdent (N ++ `statement)) : Prop := $stmt))
  let kind := if uc || adv.isOfKind ``AcSpec.advStatic then ClaimKind.other
    else if ov.isSome then .written protoC else .adaptive protoC
  modifyEnv (claimExt.addEntry · (ns ++ N, stx[3]!, tComp, kind))
  -- the programmed reading: secure as soon as the claim is
  if let (.adaptive _, some prog, none) := (kind, wT.programmed, ov) then
    let takeover ← refTo (protoC ++ `takeover)
    let (Pr, idealP, stmtI, pfI) ← prog takeover
    let M ← model
    emit (← `(command|
      /-- The ideal world, read programmed: the simulator programs the answers of an actively
      corrupted party. -/
      noncomputable def $(mkIdent (N ++ `idealProgrammed)) $Xb* :
          AC.Converter (C := $M) AC.Interface.empty ($HF ⊕ᵢ ($Pr ⊕ᵢ $EF)) := $idealP))
    emit (← `(command|
      /-- The ideal world's layer, programmed, is the default one with the takeover on top. -/
      theorem $(mkIdent (N ++ `idealProgrammed_equiv)) $Xb* : $stmtI := by $pfI:tactic))
    emit (← `(command|
      /-- The real world, read programmed: the adversary programs the answers of an actively corrupted
      party. -/
      noncomputable def $(mkIdent (N ++ `realProgrammed)) $Xb* :
          AC.Converter (C := $M) AC.Interface.empty ($HF ⊕ᵢ ($Pr ⊕ᵢ $ER)) :=
        AC.Converter.comp (AC.Converter.realWorld $(wR.world) $(← refTo (protoC ++ `programmed)))
          (AC.Converter.parR _ (AC.Converter.relay (AC.Relabel.assoc $Pr $A $(wR.E))))))
    let realP ← refTo (ns ++ N ++ `realProgrammed)
    let idealPr ← refTo (ns ++ N ++ `idealProgrammed)
    let eqI ← refTo (ns ++ N ++ `idealProgrammed_equiv)
    let pf ← `(ACLang.AdvConstructs.takeover (ACLang.downClosed_downClosure _)
      $(← refTo (protoC ++ `takeover_transparent)) h
      (fun $Xi => ACLang.world_takeover _ $(← refTo (protoC ++ `programmed_equiv)) :
        ∀ $Xi, $realP $Xi ≈ AC.Converter.realWorld ($real) $takeover)
      (fun $Xi => ACLang.world_takeover _ ($eqI $Xi) :
        ∀ $Xi, $idealPr $Xi ≈ AC.Converter.realWorld ($ideal) $takeover))
    let st ← refTo (ns ++ N ++ `statement)
    let idleP ← `(ACLang.idleBeside $Pr $Zt)
    let D := mkIdent `D
    emit (← `(command|
      /-- **The claim holds in the programmed reading too**: the adversary may program the answers of
      an actively corrupted party, at the same advantage, the takeover absorbed. -/
      theorem $(mkIdent (N ++ `programmed)) : $st →
          AC.AdvConstructs (C := $M) (ER := fun _ => $Pr ⊕ᵢ $ER) (EF := fun _ => $Pr ⊕ᵢ $EF)
            (AC.AdvModel.Adaptive $ℓ $Zs) $ℓ (fun $Xi => $realP $Xi) (fun $Xi => $idealPr $Xi)
            (fun _ => AC.Converter.comp (AC.Converter.parR $Pr $βR) $idleP)
            (fun _ => AC.Converter.comp (AC.Converter.parR $Pr $βF) $idleP)
            (fun $Xi => AC.Converter.parR $Pr ($(← dec σ) $Xi))
            (fun $Xi $D => $(← dec εa) $Xi (AC.Converter.comp (AC.Converter.comp
              (AC.Converter.act $takeover $Zt) (AC.Converter.parR $HF $idleP)) $D))
            (fun $Xi $D => $(← dec εs) $Xi (AC.Converter.comp (AC.Converter.act $takeover $ER) $D)) :=
        fun h => $pf))

/-- **Elaborate `claim c : R -[ π, e ]-> T where …`**. -/
def elabClaim (stx : Syntax) : CommandElabM Unit := do
  let N := stx[1]!.getId
  let ns ← getCurrNamespace
  let M ← model
  if stx[10]!.getNumArgs > 0 then
    let tComp := stx[9]!
    return ← elabAdvClaim stx (← readRes stx[3]!) (.leaf tComp[0]!.getId tComp[2]!) tComp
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
