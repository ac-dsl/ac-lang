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

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-! ## Bundles -/

/-- What a claim assumes: a resource, or components side by side, grouped as written. -/
inductive Comp where
  | leaf (name : Name) (term : Syntax)
  | group (parts : Array Comp)
deriving Inhabited

/-- A component, `name : R`, or components grouped, `[ … ]`. -/
partial def readComp (c : Syntax) : CommandElabM Comp := do
  if c.isOfKind ``AcSpec.nested then return .group (← c[1]!.getSepArgs.mapM readComp)
  if c.isOfKind ``AcSpec.comp then return .leaf c[0]!.getId c[2]!
  throwErrorAt c "a power of a resource is built by a pipeline"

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

/-- The bundle's system: its components paired, nested as written. -/
partial def Comp.world : Comp → CommandElabM Term
  | .leaf _ t => do
    let (c, _, _, args) ← resRef t
    refTo c args
  | .group ps => do nestR (← ps.mapM (·.world)) (fun a b => `(AC.Converter.pair $a $b)) (← `(()))

/-- The bundle's honest (`H`) or adversarial (`E`) interface in the core. -/
partial def Comp.iface (sel : Name) : Comp → CommandElabM Term
  | .leaf _ t => do
    let (c, _, _, args) ← resRef t
    `(($(← refTo (c ++ sel) args)).iface)
  | .group ps => do nestR (← ps.mapM (·.iface sel)) (fun a b => `($a ⊕ᵢ $b)) (← `(()))

/-- The bundle as a converter sees it. -/
partial def Comp.view (sel : Sel) : Comp → CommandElabM View
  | .leaf n t => return .sum #[(n, ← faceOfRef t sel)]
  | .group ps => return .sum (← ps.mapM fun p => return (`_part, ← p.view sel))

/-- The patterns selecting each component's ports, nested as the bundle is. -/
partial def Comp.pats (x : Ident) : Comp → CommandElabM (Array Term)
  | .leaf .. => return #[x]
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
    genFace N M binders args ⟨`out, outQs⟩
    let full := (← getCurrNamespace) ++ N
    pure (.face full `out outQs (← refTo (full ++ `out) args))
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
    pure (.face b.decl `out out (← refTo (b.decl ++ `out) bargs))
  return (← refTo b.decl bargs, view)

/-- What blocks a bundle: its components' blocking converters side by side, and their outside. -/
partial def Comp.blocked : Comp → CommandElabM (Term × View × Term)
  | .leaf n t => do
    let (b, v) ← blockingFor t
    return (b, .sum #[(n, v)], ← `(($(← v.iface)).iface))
  | .group ps => do
    let bs ← ps.mapM (·.blocked)
    return (← nestR (bs.map (·.1)) (fun a b => `(AC.Converter.par $a $b)) (← `(())),
      .sum (bs.map fun b => (`_part, b.2.1)),
      ← nestR (bs.map (·.2.2)) (fun a b => `($a ⊕ᵢ $b)) (← `(())))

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
inductive ClaimKind | plain | adaptive | other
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

/-- **Elaborate `claim c : R -[ π, e ]-> T against … where …`**: a construction against an
adversary model (`AC.AdvConstructs`, or `AC.UCAdaptiveConstructs` for `uc`).

* the real world is the corruptible protocol's (`AC.Converter.realWorld`), the same for every
  honest set;
* the ideal world for the honest set `X` is the target, each corruptible party's face watched
  (`CIface.watched`), and seen when the party is outside `X`;
* the simulator, for `X`, plays each corruptible party's adversary face and the assumed resources'
  adversarial faces, from the watched faces and the target's adversarial face;
* nobody attacking, the adversary faces are idle (`ACLang.idle`). -/
def elabAdvClaim (stx : Syntax) (R T : Comp) (tComp : Syntax) : CommandElabM Unit := do
  let N := stx[1]!.getId
  let ns ← getCurrNamespace
  let M ← model
  let adv := (stx[10]!)[1]!
  let uc := adv.isOfKind ``AcSpec.advUC
  let protoC ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[5]!
  let some info := (protocolExt.getState (← getEnv)).find? protoC
    | throwErrorAt stx[5]! "`{protoC}` is not a protocol"
  if info.corrupt.isEmpty then throwErrorAt adv "`{protoC}` has no corruptible party"
  let partyT := mkIdent `String
  let (tc, tIt, _, tArgs) ← resRef tComp[2]!
  let parties := tIt.honest
  let tName := tComp[0]!.getId
  let x ← fresh
  -- the honest side: the target's honest ports, then the corruption ports
  let HT ← `(($(← refTo (tc ++ `H) tArgs)).iface)
  let ET ← `(($(← refTo (tc ++ `E) tArgs)).iface)
  let Wc ← nestR (← info.corrupt.mapM fun _ => `((ACLang.CIface.corruption (C := $M)).iface))
    (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  let HF ← `($HT ⊕ᵢ $Wc)
  -- each corruptible party: its index, the target's face there, the real adversary face, the watch
  let mut cIdx : Array Nat := #[]
  let mut watchViews : Array (Name × View) := #[]
  let mut advViews : Array (Name × View) := #[]
  let mut watchIfaces : Array Term := #[]
  let mut advIfaces : Array Term := #[]
  let mut κs : Array Term := #[]
  let mut corrViews : Array (Name × View) := #[]
  for h : ip in [0:parties.size] do
    let f := parties[ip]
    let TP ← refTo (tc ++ f.name) tArgs
    let some (_, active, cn) := info.corrupt.find? (·.1 == f.name)
      | κs := κs.push (← `(AC.Converter.id ($TP).iface)); continue
    cIdx := cIdx.push ip
    let tLeaves ← (View.face tc f.name f.questions TP).leaves
    let opt (t : Option Term) : CommandElabM (Option Term) := do
      return some (← `(Option $(← payloadType t)))
    -- the watched face: the record, and the party's questions asked in its name
    let logTy ← `(List (ACLang.Event $TP))
    let leak : Question :=
      { tag := `Leak, payload := none, reply := `Log, answer := some logTy, ref := .missing }
    let ws ← tLeaves.mapM fun l => do
      return Leaf.mk [l.q.tag] { l.q with answer := ← opt l.q.answer }
        (← `(ACLang.AdvPort.inside $(l.port)))
    let watchI ← `(ACLang.CIface.watch $TP)
    let leakLeaf := Leaf.mk [`Leak] leak (← `(ACLang.AdvPort.leak))
    watchViews := watchViews.push (f.name, .raw (#[leakLeaf] ++ ws) watchI)
    watchIfaces := watchIfaces.push (← `(($watchI).iface))
    -- the real adversary face: the leak, and the party's inside
    let hP ← refTo (protoC ++ cn ++ `handler)
    let advI ← `(ACLang.CIface.Handler.advOf $hP)
    let inner : View := .sum (← info.comps.filterMapM fun (n, t) => do
      let (c, it, _, args) ← resRef t
      match it.honest.find? (·.name == f.name) with
      | some fc => return some (n, View.face c f.name fc.questions (← refTo (c ++ f.name) args))
      | none => return none)
    let as ← (← inner.leaves).mapM fun l => do
      return Leaf.mk l.path { l.q with answer := ← opt l.q.answer }
        (← `(ACLang.AdvPort.inside $(l.port)))
    let leakTy ← `((($advI).A ACLang.AdvPort.leak))
    let leakR : Question := { leak with answer := some leakTy }
    let leakLeafR := Leaf.mk [`Leak] leakR (← `(ACLang.AdvPort.leak))
    advViews := advViews.push (f.name, .raw (#[leakLeafR] ++ as) advI)
    let corrQ : Question :=
      { tag := `Corrupt, payload := none, reply := `Corrupted, answer := none, ref := .missing }
    corrViews := corrViews.push (f.name,
      .raw #[Leaf.mk [`Corrupt] corrQ (← `(()))] (← `(ACLang.CIface.corruption (C := $M))))
    advIfaces := advIfaces.push (← `(($advI).iface))
    let mode ← if active then `(ACLang.Mode.active) else `(ACLang.Mode.passive)
    let dflt ← dfltFor TP tLeaves
    let seen ← if uc then `(false) else
      `(@decide ($(Syntax.mkStrLit f.name.toString) ∉ $(mkIdent `X)) (Classical.dec _))
    κs := κs.push (← `(ACLang.CIface.Handler.conv (pure (false, [], ()))
      (ACLang.CIface.watched $TP $mode $dflt $seen)))
  let L ← nestR watchIfaces (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  let A ← nestR advIfaces (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  let ER ← `($A ⊕ᵢ $(← R.iface `E))
  let EF ← `($L ⊕ᵢ $ET)
  let Xi := mkIdent `X
  let Xb : Array (TSyntax ``bracketedBinder) ←
    if uc then pure #[] else pure #[← `(bracketedBinderF| ($Xi : Set $partyT))]
  let Xarg : Array Term := if uc then #[] else #[mkIdent `X]
  -- the ideal world: the target, its parties' faces watched and regrouped
  let tParts ← (Array.range parties.size).mapM fun ip => do
    `(($(← refTo (tc ++ parties[ip]!.name) tArgs)).iface)
  let split ← relabelId HT (← nestR tParts (fun a b => `($a ⊕ᵢ $b)) (← `(())))
    (← (Array.range parties.size).mapM fun ip => injTerm parties.size ip x)
  let (fAlts, pAlts) ← regroup parties.size cIdx x
  let par ← nestR κs (fun a b => `(AC.Converter.par $a $b)) (← `(()))
  let κ ← `(AC.Converter.comp (AC.Converter.relay $split) (AC.Converter.comp $par (AC.Converter.relay
      ({ f := fun $fAlts:matchAlt*, hIn := fun $pAlts:matchAlt*, hOut := fun $pAlts:matchAlt* } :
        AC.Relabel _ (($HF) ⊕ᵢ $L)))))
  emit (← `(command|
    /-- The ideal world: the target, its corruptible parties' faces watched. -/
    noncomputable def $(mkIdent (N ++ `ideal)) $Xb* :
        AC.Converter (C := $M) AC.Interface.empty ($HF ⊕ᵢ $EF) :=
      AC.Converter.comp (AC.Converter.comp $(← T.world) (AC.Converter.parL $κ $ET))
        (AC.Converter.relay (AC.Relabel.assoc _ _ _))))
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
  let ps := parties.map (·.name)
  let fields := (← readItems (its.filter fun i => i.isOfKind ``AcSpec.stateDef ||
    i.isOfKind ``AcSpec.stateDraw)).fields
  let handlers := (its.filter (·.isOfKind ``AcSpec.handler)).map fun h =>
    ({ stx := h.setArg 4 (partyNames ps h[4]!) } : Handler)
  let inner : View := .sum #[(tName, .sum #[(`_watch, .sum watchViews),
    (`_eve, ← faceOfRef tComp[2]! .eve)])]
  let outer : View := .sum #[(`_adv, .sum advViews), (`_eve, ← R.view .eve)]
  let simParams ← if uc then pure #[] else
    pure #[Xb[0]!.raw, (← `(bracketedBinderF| [DecidablePred (· ∈ $Xi)])).raw]
  genConv (N ++ `sim) inner outer fields handlers simIt (params := simParams) (fill := skip)
  let innerPats ← (Array.range cIdx.size).mapM fun ic => do `(Sum.inl $(← injTerm cIdx.size ic x))
  let σ ← `(AC.Converter.comp (AC.Converter.relay $(← relabelId EF (← `(($(← inner.iface)).iface))
      (innerPats.push (← `(Sum.inr $x))))) (AC.Converter.comp $(← refTo (ns ++ N ++ `sim) Xarg)
      (AC.Converter.relay $(← relabelId (← `(($(← outer.iface)).iface)) ER
        (innerPats ++ (← (← R.pats x).mapM fun p => `(Sum.inr $p)))))))
  -- nobody attacking: the adversary faces idle; the resources blocked as in any claim
  let (βs, zView, Z) ← R.blocked
  let (βT, zT) ← blockingFor tComp[2]!
  let Zt ← `(($(← zT.iface)).iface)
  genAdapter (N ++ `adapter) zView zT
  emit (← `(command|
    noncomputable def $(mkIdent (N ++ `zeta)) := AC.Converter.comp (AC.Converter.relay
      $(← relabelId Z (← `(($(← zView.iface)).iface)) (← R.pats x))) $(← refTo (ns ++ N ++ `adapter))))
  let βR ← `(AC.Converter.comp (AC.Converter.par (ACLang.idle $A) $βs)
      (AC.Converter.comp (AC.Converter.relay (AC.Relabel.leftUnitor _)) $(← refTo (ns ++ N ++ `zeta))))
  let βF ← `(AC.Converter.comp (AC.Converter.par (ACLang.idle $L) $βT)
      (AC.Converter.relay (AC.Relabel.leftUnitor $Zt)))
  -- the errors: a reduction, for honest set `X`, sees what the distinguisher sees
  let reductions := stx[13]!.getArgs.filter (·.isOfKind ``AcSpec.redDecl)
  let reduction (rn : Name) (avail : Bool) : CommandElabM Term := do
    let some it := reductions.find? (·[1]!.getId == rn)
      | throwError "the `where` block declares no reduction `{rn}`"
    let G ← readRes it[3]!
    let honest : View := .sum #[(`_h, ← T.view .honest), (`_c, .sum corrViews)]
    let outer : View := .sum #[(`_honest, honest),
      (`_adv, ← if avail then pure zT else do pure (.sum #[(`_a, .sum advViews), (`_e, ← R.view .eve)]))]
    let gView : View := .sum #[(`_honest, ← G.view .honest), (`_eve, ← G.view .eve)]
    let it' := it[5]!.getArgs
    let fields := (← readItems (it'.filter fun i => i.isOfKind ``AcSpec.stateDef ||
      i.isOfKind ``AcSpec.stateDraw)).fields
    let handlers := (it'.filter (·.isOfKind ``AcSpec.handler)).map fun h =>
      ({ stx := h.setArg 4 (partyNames ps h[4]!) } : Handler)
    genConv (N ++ rn) gView outer fields handlers it (params := simParams)
    let corrPats ← (Array.range cIdx.size).mapM fun ic => injTerm cIdx.size ic x
    let hPats ← (#[← `(Sum.inl $x)] ++ (← corrPats.mapM fun p => `(Sum.inr $p))).mapM
      fun p => `(Sum.inl $p)
    let aPats : Array Term ← if avail then pure #[← `(Sum.inr $x)] else
      pure ((← corrPats.mapM fun p => `(Sum.inr (Sum.inl $p))) ++
        (← (← R.pats x).mapM fun p => `(Sum.inr (Sum.inr $p))))
    `(AC.Converter.comp (AC.Converter.relay $(← relabelId (← `(($(← G.iface `H)) ⊕ᵢ ($(← G.iface `E))))
        (← `(($(← gView.iface)).iface)) (← (Comp.group #[G, G]).pats x)))
      (AC.Converter.comp $(← refTo (ns ++ N ++ rn) Xarg) (AC.Converter.relay
        $(← relabelId (← `(($(← outer.iface)).iface)) (← `($HF ⊕ᵢ $(if avail then Zt else ER)))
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
  let RW ← `(AC.Converter.realWorld $(← R.world) $(← refTo (protoC ++ `corruptible)))
  let ℓ ← refTo (protoC ++ `label)
  let stmt ← if uc then
      `(AC.UCAdaptiveConstructs (C := $M) $ℓ $Zs $RW
        $(← refTo (ns ++ N ++ `ideal)) $βR $βF $σ $εa $εs)
    else
      let model ← if adv.isOfKind ``AcSpec.advStatic then `(AC.AdvModel.Static) else `(AC.AdvModel.Adaptive)
      `(AC.AdvConstructs (C := $M) (ER := fun _ => $ER) (EF := fun _ => $EF)
        ($model $ℓ $Zs) $ℓ (fun _ => $RW)
        (fun $Xi => $(← refTo (ns ++ N ++ `ideal) #[Xi])) (fun _ => $βR) (fun _ => $βF)
        (fun $Xi => haveI := Classical.decPred (· ∈ $Xi); $σ)
        (fun $Xi => haveI := Classical.decPred (· ∈ $Xi); $εa)
        (fun $Xi => haveI := Classical.decPred (· ∈ $Xi); $εs))
  emit (← `(command|
    /-- The claim's statement: against the adversary model, the protocol constructs what it builds. -/
    noncomputable def $(mkIdent (N ++ `statement)) : Prop := $stmt))
  let kind := if uc || adv.isOfKind ``AcSpec.advStatic then ClaimKind.other else .adaptive
  modifyEnv (claimExt.addEntry · (ns ++ N, stx[3]!, tComp, kind))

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
  let mut sim := false
  let mut reductions : Array (Name × Syntax) := #[]
  for it in stx[13]!.getArgs do
    match it.getKind with
    | ``AcSpec.simDecl | ``AcSpec.simSkip =>
      if (optGroup it[2]!).isSome then throwErrorAt it[2]! "`for X` names an honest set; nobody is \
        corrupted here"
      let skip := it.isOfKind ``AcSpec.simSkip
      if !skip && (optGroup it[3]!).isSome then throwErrorAt it[3]! "`uses` is not supported yet"
      let it' := if skip then #[] else (it[5]!).getArgs
      let fields := (← readItems (it'.filter fun i => i.isOfKind ``AcSpec.stateDef ||
        i.isOfKind ``AcSpec.stateDraw)).fields
      let handlers := (it'.filter (·.isOfKind ``AcSpec.handler)).map ({ stx := · })
      genConv simN (← T.view .eve) (← R.view .eve) fields handlers it
      sim := true
    | ``AcSpec.redDecl => reductions := reductions.push (it[1]!.getId, it)
    | ``AcSpec.idealDecl => throwErrorAt it "`ideal` names the ideal world of an honest set; nobody \
        is corrupted here"
    | _ => throwErrorAt it "unexpected item"
  unless sim do throwErrorAt stx "a claim declares its simulator"
  -- the worlds
  let ER ← R.iface `E
  let HF ← T.iface `H
  let x ← fresh
  let pats ← R.pats x
  -- the protocol, behind the relay from the pair's ports to its classical interface
  let protoC ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[5]!
  let π ← refTo protoC
  -- the simulator, behind the relay from its classical interface to the pair's
  let σ ← `(AC.Converter.comp $(← refTo (ns ++ simN))
      (AC.Converter.relay $(← relabelId (← `(($(← (← R.view .eve).iface)).iface)) ER pats)))
  -- blocking: the components' side by side, adapted to the target's outside; and the target's
  let (βs, zView, Z) ← R.blocked
  let (βT, zT) ← blockingFor tComp[2]!
  genAdapter (N ++ `adapter) zView zT
  emit (← `(command|
    /-- The adapter from what blocks the assumed resources to the target's benign outside. -/
    noncomputable def $(mkIdent (N ++ `zeta)) := AC.Converter.comp (AC.Converter.relay
      $(← relabelId Z (← `(($(← zView.iface)).iface)) pats)) $(← refTo (ns ++ N ++ `adapter))))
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
    let advCore ← if avail then `(($(← zT.iface)).iface) else pure ER
    let oPats ← (Comp.group #[T, if avail then T else R]).pats x
    let _ := oPats
    `(AC.Converter.comp (AC.Converter.relay $(← relabelId (← `(($(← G.iface `H)) ⊕ᵢ ($(← G.iface `E))))
        (← `(($(← gView.iface)).iface)) gPats))
      (AC.Converter.comp $(← refTo (ns ++ N ++ rn)) (AC.Converter.relay
        $(← relabelId (← `(($(← outer.iface)).iface)) (← `($HF ⊕ᵢ $advCore))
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
