/-
# Corruptible protocols

A protocol some of whose parties say `corrupted:` is also generated corruptible: each such party's
engine (`ACLang.Adaptive.Corrupt`), the protocol on the resources below watched, its labels and the
proof that it passes corruptions on; and, for an actively corruptible party, the programmed reading
and `π.takeover` (`ACLang.Adaptive.Takeover`).
-/
import ACLang.Elab.Protocol
import ACLang.Adaptive.Takeover.Basic
import ACLang.Adaptive.Corrupt.Basic
import ACLang.Adaptive.Compose

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- The answers a party gives once actively corrupted: each question's answer type's `default`. -/
def dfltFor (O : Term) (leaves : Array Leaf) : CommandElabM Term := do
  if leaves.isEmpty then return ← `((fun j => nomatch j : ∀ j, ($O).A j))
  let alts ← leaves.mapM fun l => do
    `(matchAltExpr| | $(l.port) => (default : $(← payloadType l.q.answer)))
  `((fun $alts:matchAlt* : ∀ j, ($O).A j))

/-- A custom `corrupted:` block's adversary face `E`. -/
def customFace (block : Syntax) : CommandElabM Face := do
  let it ← readItems (block[2]!.getArgs.filter fun i =>
    i.isOfKind ``AcSpec.ifaceOne || i.isOfKind ``AcSpec.ifaceMany)
  if it.faces.any (·.name != `E) then
    throwErrorAt block "a corrupted party's own face, for the adversary, is `E`"
  return (it.faces.find? (·.name == `E)).getD { name := `E, questions := #[] }

/-- That face, of the converter `N`, as a view. -/
def customView (N : Name) (block : Syntax) : CommandElabM View := do
  return .face N `E (← customFace block).questions (← refTo (N ++ `E)) false

/-- The relabelling that regroups, party by party, `party ⊕ corruption ⊕ adversary` into the honest
ports, then the corruption ports, then the adversary faces: where each port goes. -/
def regroup (n : Nat) (corrupt : Array Nat) (x : Ident) : CommandElabM (Array (Term × Option Term)) := do
  let mut out := #[]
  for ip in [0:n] do
    let ic? := corrupt.findIdx? (· == ip)
    let own ← if ic?.isSome then `(Sum.inl (Sum.inl $x)) else pure (x : Term)
    out := out.push (← `(Sum.inl (Sum.inl $(← injTerm n ip x))), some (← injTerm n ip own))
    if let some ic := ic? then
      out := out.push (← `(Sum.inl (Sum.inr $(← injTerm corrupt.size ic x))),
        some (← injTerm n ip (← `(Sum.inl (Sum.inr $x)))))
      out := out.push (← `(Sum.inr $(← injTerm corrupt.size ic x)), some (← injTerm n ip (← `(Sum.inr $x))))
  return out

/-! ## The programmed reading

`ACLang.Adaptive.Takeover` reads active corruption a second way: the adversary programs a corrupted
party's answers. A protocol's engines and an ideal world's faces form a **layer** — the parties'
converters side by side, regrouped — and the programmed layer is the default one followed by one
converter, `π.takeover`, on the honest ports. What follows generates the regroupings and the proof. -/

/-- A party of a layer, as the programmed reading sees it. -/
structure TParty where
  /-- The party's face of what is built. -/
  face : Term
  /-- `none` if it is not corruptible; else whether actively. -/
  active : Option Bool
  /-- Its answers once actively corrupted. -/
  dflt : Term
  /-- Its adversary face, beside its face, if it is corruptible. -/
  adv : Term
  /-- Its name, as a label. -/
  label : Term
deriving Inhabited

/-- The positions of the corruptible parties among all, and of the active ones. -/
def TParty.indices (ps : Array TParty) : Array (Option Nat) × Array (Option Nat) := Id.run do
  let mut ic := #[]
  let mut ia := #[]
  let mut c := 0
  let mut a := 0
  for p in ps do
    ic := ic.push (if p.active.isSome then some c else none)
    ia := ia.push (if p.active == some true then some a else none)
    if p.active.isSome then c := c + 1
    if p.active == some true then a := a + 1
  return (ic, ia)

/-- The programs of the active parties. -/
def programsOf (M : Term) (ps : Array TParty) : CommandElabM Term := do
  let progs ← (ps.filter (·.active == some true)).mapM fun p => `((ACLang.CIface.program $(p.face)).iface)
  nestR progs (fun a b => `($a ⊕ᵢ $b)) (← `((AC.Interface.empty (C := $M))))

/-- The programmed layer's regrouping: `face ⊕ corruption ⊕ program ⊕ adversary`, party by party,
into the honest ports, the corruption ports, then the programs and the adversary faces. -/
def regroupP (ps : Array TParty) (x : Ident) : CommandElabM (Array (Term × Option Term)) := do
  let n := ps.size
  let (ics, ias) := TParty.indices ps
  let nc := (ics.filterMap id).size
  let na := (ias.filterMap id).size
  let mut out := #[]
  for h : ip in [0:n] do
    let p := ps[ip]
    let at_ (t : Term) := injTerm n ip t
    match p.active, ics[ip]!, ias[ip]! with
    | none, _, _ => out := out.push (← `(Sum.inl (Sum.inl $(← injTerm n ip x))), some (← at_ x))
    | some act, some ic, ia =>
      let (own, corr) ← if act then pure (← `(Sum.inl (Sum.inl (Sum.inl $x))), ← `(Sum.inl (Sum.inl (Sum.inr $x))))
        else pure (← `(Sum.inl (Sum.inl $x)), ← `(Sum.inl (Sum.inr $x)))
      out := out.push (← `(Sum.inl (Sum.inl $(← injTerm n ip x))), some (← at_ own))
      out := out.push (← `(Sum.inl (Sum.inr $(← injTerm nc ic x))), some (← at_ corr))
      if let some ia := ia then
        out := out.push (← `(Sum.inr (Sum.inl $(← injTerm na ia x))), some (← at_ (← `(Sum.inl (Sum.inr $x)))))
      out := out.push (← `(Sum.inr (Sum.inr $(← injTerm nc ic x))), some (← at_ (← `(Sum.inr $x))))
    | _, _, _ => throwError "internal: corruptible party without index"
  return out

/-- **The programmed layer is the default one followed by `π.takeover`**: the proof, given each
party's equation (`leafEq`, for the active ones) and its adversary faces `A`. -/
def layerProof (M : Term) (ps : Array TParty) (leafEq : Term) (A : Term) (x : Ident) :
    CommandElabM (TSyntax `tactic) := do
  let n := ps.size
  let (ics, _) := TParty.indices ps
  let nc := (ics.filterMap id).size
  let hpar ← nestR (← ps.mapM fun p => if p.active == some true then pure leafEq
      else `(ACLang.equiv_comp_id _)) (fun a b => `(ACLang.par_comp_equiv $a $b)) (← `(()))
  let hU ← nestR (← ps.mapM fun p => match p.active with
      | some true => `(ACLang.unzips_beside _ _ _)
      | some false => `(ACLang.unzips_id (ACLang.CIface.sumRelabel _ _) (ACLang.CIface.sumRelabel' _ _)
          (fun _ => rfl))
      | none => `(ACLang.unzips_self _)) (fun a b => `(ACLang.Unzips.par $a $b)) (← `(()))
  -- the adversary faces, a part for every party
  let L ← nestR (← ps.mapM fun p => if p.active.isSome then `(($(p.adv)).iface)
      else `((AC.Interface.empty (C := $M)))) (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  -- the corruptible parties' adversary faces, matched with theirs among all
  let mut wPats := #[]
  let mut w'Pats := #[]
  for h : ip in [0:n] do
    match ps[ip].active, ics[ip]! with
    | some _, some ic =>
      wPats := wPats.push (← injTerm n ip x, some (← injTerm nc ic x))
      w'Pats := w'Pats.push (← injTerm nc ic x, some (← injTerm n ip x))
    | _, _ => wPats := wPats.push (← injTerm n ip x, none)
  let w ← relabelOf A L wPats x
  let w' ← relabelOf L A w'Pats x
  `(tactic| (
    refine ACLang.layer_takeover $hpar (ACLang.Unzips.slide $hU _ _ _ _ $w $w' ?_ ?_ ?_)
    all_goals ports_rfl))

/-- **`π.takeover`**: each active party's `κ`, on its face and corruption port of the honest ports
`HT ⊕ Wc`, the programs beside; and the proof that it passes corruptions on. -/
def genTakeover (N : Name) (M : Term) (ps : Array TParty) (HT Wc : Term) (ℓ : Term) (x : Ident) :
    CommandElabM Unit := do
  let n := ps.size
  let (ics, ias) := TParty.indices ps
  let nc := (ics.filterMap id).size
  let na := (ias.filterMap id).size
  let P ← programsOf M ps
  let corr (f : Term) := `(ACLang.CIface.sum $f ACLang.CIface.corruption)
  let Ks ← ps.mapM fun p => match p.active with
    | some true => `(ACLang.CIface.Handler.conv ACLang.takeoverInit (ACLang.takeover true $(p.dflt)))
    | some false => do `(AC.Converter.id ($(← corr p.face)).iface)
    | none => `(AC.Converter.id ($(p.face)).iface)
  let dom ← nestR (← ps.mapM fun p => if p.active.isSome then do `(($(← corr p.face)).iface)
      else `(($(p.face)).iface)) (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  let cod ← nestR (← ps.mapM fun p => match p.active with
      | some true => do `((ACLang.CIface.sum $(← corr p.face) (ACLang.CIface.program $(p.face))).iface)
      | some false => do `(($(← corr p.face)).iface)
      | none => `(($(p.face)).iface)) (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  let mut k₁ := #[]
  let mut k₂ := #[]
  for h : ip in [0:n] do
    let p := ps[ip]
    let at_ (t : Term) := injTerm n ip t
    match p.active, ics[ip]! with
    | some act, some ic =>
      k₁ := k₁.push (← at_ (← `(Sum.inl $x)), some (← `(Sum.inl $(← injTerm n ip x))))
      k₁ := k₁.push (← at_ (← `(Sum.inr $x)), some (← `(Sum.inr $(← injTerm nc ic x))))
      let (own, c) ← if act then pure (← `(Sum.inl (Sum.inl $x)), ← `(Sum.inl (Sum.inr $x)))
        else pure (← `(Sum.inl $x), ← `(Sum.inr $x))
      k₂ := k₂.push (← `(Sum.inl (Sum.inl $(← injTerm n ip x))), some (← at_ own))
      k₂ := k₂.push (← `(Sum.inl (Sum.inr $(← injTerm nc ic x))), some (← at_ c))
      if let some ia := ias[ip]! then
        k₂ := k₂.push (← `(Sum.inr $(← injTerm na ia x)), some (← at_ (← `(Sum.inr $x))))
    | _, _ =>
      k₁ := k₁.push (← at_ x, some (← `(Sum.inl $(← injTerm n ip x))))
      k₂ := k₂.push (← `(Sum.inl (Sum.inl $(← injTerm n ip x))), some (← at_ x))
  let HU ← `($HT ⊕ᵢ $Wc)
  let par ← parI Ks
  emit (← `(command|
    /-- **The takeover**: once a party is actively corrupted, its answers are the ones programmed. -/
    noncomputable def $(mkIdent (N ++ `takeover)) : AC.Converter (C := $M) $HU ($HU ⊕ᵢ $P) :=
      AC.Converter.comp (AC.Converter.relay $(← relabelOf HU dom k₁ x))
        (AC.Converter.comp $par (AC.Converter.relay $(← relabelOf cod (← `($HU ⊕ᵢ $P)) k₂ x)))))
  let pf ← nestR (← ps.mapM fun p => match p.active with
      | some true => `(ACLang.takeover_transparent $(p.label) _ _)
      | some false => `(ACLang.transparent_id (Sum.elim (fun _ => none) fun _ => some $(p.label)))
      | none => `(AC.Converter.transparent_none _)) (fun a b => `(ACLang.transparent_par $a $b)) (← `(()))
  let ns ← getCurrNamespace
  emit (← `(command|
    /-- **The takeover passes corruptions on**, and corrupts nobody else. -/
    theorem $(mkIdent (N ++ `takeover_transparent)) :
        ($(← refTo (ns ++ N ++ `takeover))).Transparent $ℓ (AC.honestLabels $ℓ $P) := by
      refine AC.Converter.Transparent.comp (AC.Converter.transparent_relay _ ?_)
        (AC.Converter.Transparent.comp $pf (AC.Converter.transparent_relay _ ?_))
      all_goals ports_rfl))

/-- `O ⊕ corruption`: a face with its corruption port. -/
def withCorr (O : Term) : CommandElabM Term := `(ACLang.CIface.sum $O ACLang.CIface.corruption)

/-- `n` corruption ports side by side. -/
def corrPorts (M : Term) (n : Nat) : CommandElabM Term := do
  sumI (← (Array.range n).mapM fun _ => `((ACLang.CIface.corruption (C := $M)).iface))

/-- A party of the corruptible protocol: its engine, its outside and inside, its adversary face, and
how the programmed reading sees it. -/
structure Engine where
  conv : Term
  out : Term
  inside : Term
  adv : Option Term
  tp : TParty
  convP : Term
  outP : Term

/-- **A party corrupted in its own way** (`corrupted:` and handlers): its adversary face `E`; once it is
corrupted, its handlers there and its overrides of its own, on its state. Returns `E`. -/
def genCustom (d : ProtocolData) (pd : PartyData) (block : Syntax) (n : Term) : CommandElabM Term := do
  let (N, M, ns, cn) := (d.N, d.M, d.ns, pd.cn)
  let its := block[2]!.getArgs
  for i in its do
    unless i.isOfKind ``AcSpec.handler || i.isOfKind ``AcSpec.ifaceOne || i.isOfKind ``AcSpec.ifaceMany do
      throwErrorAt i "a corrupted party has its own face `E` and handlers; its state is the party's"
  let hs := (its.filter (·.isOfKind ``AcSpec.handler)).map ({ stx := ·, party := pd.name } : _ → Handler)
  let isAdv (h : Handler) := h.stx[1]!.getId.components.head? == some `E
  let fE ← customFace block
  genFace (N ++ cn) M (← instBinders M #[] (fE.questions.flatMap fun q => #[q.payload, q.answer] |>.filterMap id)
    block) fE
  let vE ← customView (ns ++ N ++ cn) block
  let overrides := hs.filter (!isAdv ·)
  let (over, _) ← matchHandlers pd.outer overrides true block
  let kept ← pd.handlers.filterM fun h => do
    let (l, _) ← matchHandlers pd.outer #[h] true block
    return !over.any fun (o, _) => l.any (·.1.path == o.path)
  genConv (N ++ cn ++ `corrupted) (.sum pd.parts) pd.outer pd.fields (overrides ++ kept) block
  genConv (N ++ cn ++ `adv) (.sum pd.parts) vE pd.fields (hs.filter isAdv) block (fill := true)
  let E ← refTo (ns ++ N ++ cn ++ `E)
  emit (← `(command|
    /-- The party's engine, corrupted in its own way: it passes corruption on to the resources
    below it. -/
    noncomputable def $(mkIdent (N ++ cn ++ `corruptible)) :=
      ACLang.CIface.Handler.conv (ACLang.engineInit $(← refTo (ns ++ N ++ cn ++ `init)))
        (ACLang.CIface.Handler.custom $(← dfltFor E (← vE.leaves)) $n $(← refTo (ns ++ N ++ cn ++ `handler))
          $(← refTo (ns ++ N ++ cn ++ `corrupted ++ `handler)) $(← refTo (ns ++ N ++ cn ++ `adv ++ `handler)))))
  return E

/-- A party's engine, corruptible as it says, and its programmed reading if it is active. -/
def genEngine (d : ProtocolData) (pd : PartyData) : CommandElabM Engine := do
  let (N, ns, cn) := (d.N, d.ns, pd.cn)
  let label := Syntax.mkStrLit pd.name.toString
  let some ci := pd.corr | do
    let (c, o, u) := (← refTo (ns ++ N ++ cn), ← pd.outer.core, ← `(()))
    return { conv := c, out := o, inside := ← (View.sum pd.parts).core, adv := none, convP := c, outP := o,
             tp := { face := ← pd.outer.iface, active := none, dflt := u, adv := u, label } }
  if pd.quantum then
    throwErrorAt pd.decl "`{pd.name}` holds quantum data, which a corrupted party cannot leak: its \
      record would copy it"
  let active := isActive ci
  let m ← if active then `(true) else `(false)
  let O ← pd.outer.iface
  let dflt ← dfltFor O (← pd.outer.leaves)
  let n := Syntax.mkNumLit (toString pd.parts.size)
  let handler ← refTo (ns ++ N ++ cn ++ `handler)
  let lI ← if ci.isOfKind ``AcSpec.corruptCustom then genCustom d pd ci n else do
    emit (← `(command|
      /-- The party's engine, corruptible: it passes corruption on to the resources below it. -/
      noncomputable def $(mkIdent (N ++ cn ++ `corruptible)) :=
        ACLang.CIface.Handler.conv (ACLang.engineInit $(← refTo (ns ++ N ++ cn ++ `init)))
          (ACLang.CIface.Handler.corruptible $m $dflt $n $handler)))
    `(ACLang.CIface.Handler.leakOf $handler)
  let conv ← refTo (ns ++ N ++ cn ++ `corruptible)
  let out ← `((ACLang.CIface.sum $(← withCorr O) $lI).iface)
  let (convP, outP) ← if !active then pure (conv, out) else do
    emit (← `(command|
      /-- The party's engine, programmed: once actively corrupted, its answers are programmed. -/
      noncomputable def $(mkIdent (N ++ cn ++ `programmed)) :=
        ACLang.CIface.Handler.conv (ACLang.engineInitP $(← refTo (ns ++ N ++ cn ++ `init)))
          (ACLang.CIface.Handler.programmed $m $dflt $n $handler)))
    pure (← refTo (ns ++ N ++ cn ++ `programmed),
      ← `((ACLang.CIface.sum (ACLang.CIface.sum $(← withCorr O) (ACLang.CIface.program $O)) $lI).iface))
  return { conv, out, adv := ← `(($lI).iface), convP, outP,
           inside := ← `((ACLang.CIface.sum $(← (View.sum pd.parts).iface) (ACLang.CIface.corruptions $n)).iface),
           tp := { face := O, active := some active, dflt, adv := lI, label } }

/-- **The corruptible protocol**, if some party says `corrupted:`: each corruptible party's engine,
the protocol on the resources below watched (`π.corruptible`), its labels, the proof that it passes
corruptions on, and, with an actively corruptible party, its programmed reading. -/
def genCorruptible (d : ProtocolData) : CommandElabM Unit := do
  let (N, M, ns, parties, refs, ps, HT, x) := (d.N, d.M, d.ns, d.parties, d.refs, d.ps, d.HT, d.x)
  if ps.all (·.corr.isNone) then return
  let es ← ps.mapM (genEngine d)
  let corrupt := (Array.range ps.size).filter (ps[·]!.corr.isSome)
  -- where each party sits: its parts, as (component, face), and whether it is corruptible
  let seats := ps.map fun pd => (pd.where_, pd.corr.isSome)
  let tps := es.map (·.tp)
  -- which honest ports corrupt which party: parties are named, the same name the same party
  let Wc ← corrPorts M corrupt.size
  -- the labels of a watched resource: none on its ports, the party on each corruption port; one
  -- claim's labels of what it builds are the next one's of what it assumes, term for term
  let watchedLabel (ps : Array Name) : CommandElabM Term := do
    let ws ← elimI (← ps.mapM fun p => `(fun _ => some $(Syntax.mkStrLit p.toString)))
    `(Sum.elim (fun _ => none) $ws)
  emit (← `(command|
    /-- Which honest port corrupts which party. -/
    abbrev $(mkIdent (N ++ `label)) : ($HT ⊕ᵢ $Wc).Port → Option String :=
      $(← watchedLabel (corrupt.map (ps[·]!.name)))))
  -- below: each component, watched at the corruptible parties' faces, with their corruption ports
  let watchedAt (k : Nat) : Array Nat := (Array.range parties.size).filterMap fun ip =>
    let (w, c) := seats[ip]!
    if c then (w.find? (·.1 == k)).map (·.2) else none
  let sortNat (xs : Array Nat) := xs.qsort (· < ·)
  let HRc ← nestR (← (Array.range refs.size).mapM fun k => do
      let (_, (c, _, _, args)) := refs[k]!
      let Hk ← `(($(← refTo (c ++ `H) args)).iface)
      let ws := watchedAt k
      if ws.isEmpty then return Hk
      `($Hk ⊕ᵢ $(← corrPorts M ws.size)))
    (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  let mut altsC : Array (TSyntax ``matchAlt) := #[]
  for h : ip in [0:parties.size] do
    let (where_, c) := seats[ip]!
    if where_.isEmpty then
      let alt ← `(matchAltExpr| | $(← injTerm parties.size ip x) => nomatch $x)
      altsC := altsC.push alt
    for h : kk in [0:where_.size] do
      let (k, fi) := where_[kk]
      let nFaces := (refs.toList.getD k default).2.2.1.honest.size
      let watched := !(watchedAt k).isEmpty
      let own ← injTerm where_.size kk x
      let q ← injTerm parties.size ip (← if c then `(Sum.inl $own) else pure own)
      let face ← injTerm nFaces fi x
      let v ← injTerm refs.size k (← if watched then `(Sum.inl $face) else pure face)
      altsC := altsC.push (← `(matchAltExpr| | $q => $v))
      if c then
        -- the party's `kk`-th corruption port: component `k`'s, at this party's face
        let ws := sortNat (watchedAt k)
        let iw := (ws.findIdx? (· == fi)).getD 0
        let qc ← injTerm parties.size ip (← `(Sum.inr $(Syntax.mkNumLit (toString kk))))
        let u ← `(())
        let pc ← injTerm refs.size k (← `(Sum.inr $(← injTerm ws.size iw u)))
        altsC := altsC.push (← `(matchAltExpr| | $qc => $pc))
  let QC ← sumI (es.map (·.inside))
  let ρinC ← relabelFn HRc QC altsC
  let labelIn ← elimI (← (Array.range refs.size).mapM fun k => do
      let ws := sortNat (watchedAt k)
      if ws.isEmpty then `(fun _ => none) else
      let faces := (refs.toList.getD k default).2.2.1.honest
      watchedLabel (ws.map fun fi => faces[fi]!.name))
  emit (← `(command|
    /-- Which port below corrupts which party. -/
    abbrev $(mkIdent (N ++ `labelIn)) : ($HRc).Port → Option String := $labelIn))
  -- the corruptible protocol: the parties' outsides regrouped into honest, corruption, adversary
  let parC ← parI (es.map (·.conv))
  let P ← sumI (es.map (·.out))
  let A ← sumI (es.filterMap (·.adv))
  emit (← `(command|
    /-- The corruptible protocol, on the resources below watched: each corruptible party's corruption
    port beside the honest ports, its engine's leak beside the others. -/
    noncomputable def $(mkIdent (N ++ `corruptible)) :
        AC.Converter (C := $M) $HRc (($HT ⊕ᵢ $Wc) ⊕ᵢ $A) :=
      AC.Converter.comp (AC.Converter.relay $ρinC) (AC.Converter.comp $parC (AC.Converter.relay
        $(← relabelOf P (← `(($HT ⊕ᵢ $Wc) ⊕ᵢ $A)) (← regroup parties.size corrupt x) x)))))
  -- it passes corruptions on, and nothing else: party by party, then through the relays
  let pf ← nestR (← ps.mapM fun pd => do
      let p := Syntax.mkStrLit pd.name.toString
      match pd.corr with
      | some ci =>
        if ci.isOfKind ``AcSpec.corruptCustom then `(ACLang.custom_transparent $p _ _ _ _ _ _)
        else `(ACLang.corruptible_transparent $p _ _ _ _ _)
      | none => `(AC.Converter.transparent_none _))
    (fun a b => `(ACLang.transparent_par $a $b)) (← `(()))
  emit (← `(command|
    /-- **The corruptible protocol passes corruptions on**, and nothing else: answering a party's
    corruption port it corrupts that party below, and any other question corrupts nobody. -/
    theorem $(mkIdent (N ++ `transparent)) :
        ($(← refTo (ns ++ N ++ `corruptible))).Transparent $(← refTo (ns ++ N ++ `labelIn))
          (AC.honestLabels $(← refTo (ns ++ N ++ `label)) $A) := by
      refine AC.Converter.Transparent.comp (AC.Converter.transparent_relay _ ?_)
        (AC.Converter.Transparent.comp $pf (AC.Converter.transparent_relay _ ?_))
      all_goals ports_rfl))
  -- the programmed reading: the active parties' engines programmed, and `π.takeover` pulled out
  unless tps.any (·.active == some true) do return
  let ℓ ← refTo (ns ++ N ++ `label)
  genTakeover N M tps HT Wc ℓ x
  let Pr ← programsOf M tps
  let parP ← parI (es.map (·.convP))
  let PP ← sumI (es.map (·.outP))
  emit (← `(command|
    /-- The protocol, its active parties' engines programmed: the programs beside the adversary
    faces. -/
    noncomputable def $(mkIdent (N ++ `programmed)) :
        AC.Converter (C := $M) $HRc (($HT ⊕ᵢ $Wc) ⊕ᵢ ($Pr ⊕ᵢ $A)) :=
      AC.Converter.comp (AC.Converter.relay $ρinC) (AC.Converter.comp $parP (AC.Converter.relay
        $(← relabelOf PP (← `(($HT ⊕ᵢ $Wc) ⊕ᵢ ($Pr ⊕ᵢ $A))) (← regroupP tps x) x)))))
  let pf ← layerProof M tps (← `(ACLang.engineP_equiv _ _ _ _ _ _)) A x
  emit (← `(command|
    /-- **The programmed reading of the protocol is the default one, with the takeover on top.** -/
    theorem $(mkIdent (N ++ `programmed_equiv)) :
        $(← refTo (ns ++ N ++ `programmed)) ≈
          AC.Converter.comp $(← refTo (ns ++ N ++ `corruptible))
            (AC.Converter.act $(← refTo (ns ++ N ++ `takeover)) $A) := by
      $pf:tactic))

end ACLang.Elab
