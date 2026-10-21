/-
# Corruptible protocols

A protocol some of whose parties say `corrupted:` is also generated corruptible: each such party's
engine (`ACLang.Adaptive.Corrupt`), the protocol on the resources below watched, its labels and the
proof that it passes corruptions on; and, for an actively corruptible party, the programmed reading
and `π.takeover` (`ACLang.Adaptive.Takeover`).
-/
import ACLang.Elab.Protocol
import ACLang.Adaptive.Takeover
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
ports, then the corruption ports, then the adversary faces: its `f`, and its proofs. -/
def regroup (n : Nat) (corrupt : Array Nat) (x : Ident) :
    CommandElabM (Array (TSyntax ``matchAlt) × Array (TSyntax ``matchAlt)) := do
  let mut fAlts := #[]
  let mut pAlts := #[]
  for ip in [0:n] do
    let ic? := corrupt.findIdx? (· == ip)
    let own ← if ic?.isSome then `(Sum.inl (Sum.inl $x)) else pure (x : Term)
    let q ← `(Sum.inl (Sum.inl $(← injTerm n ip x)))
    fAlts := fAlts.push (← `(matchAltExpr| | $q => $(← injTerm n ip own)))
    pAlts := pAlts.push (← `(matchAltExpr| | $q => rfl))
    if let some ic := ic? then
      let qc ← `(Sum.inl (Sum.inr $(← injTerm corrupt.size ic x)))
      fAlts := fAlts.push (← `(matchAltExpr| | $qc => $(← injTerm n ip (← `(Sum.inl (Sum.inr $x))))))
      pAlts := pAlts.push (← `(matchAltExpr| | $qc => rfl))
      let qa ← `(Sum.inr $(← injTerm corrupt.size ic x))
      fAlts := fAlts.push (← `(matchAltExpr| | $qa => $(← injTerm n ip (← `(Sum.inr $x)))))
      pAlts := pAlts.push (← `(matchAltExpr| | $qa => rfl))
  return (fAlts, pAlts)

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
  let mut wPats := #[]
  let mut w'Pats := #[]
  let mut huPats := #[]
  let mut hvPats := #[]
  let (_, ias) := TParty.indices ps
  let na := (ias.filterMap id).size
  for h : ip in [0:n] do
    let p := ps[ip]
    let inl (t : Term) : CommandElabM Term := `(Sum.inl $t)
    let inr (t : Term) : CommandElabM Term := `(Sum.inr $t)
    match p.active, ics[ip]! with
    | some _, some ic =>
      wPats := wPats.push (← injTerm n ip x, some (← injTerm nc ic x))
      w'Pats := w'Pats.push (← injTerm nc ic x, some (← injTerm n ip x))
      huPats := huPats ++ #[(← inl (← injTerm n ip (← inl x)), true),
        (← inl (← injTerm n ip (← inr x)), true), (← inr (← injTerm n ip x), true)]
      hvPats := hvPats ++ #[(← inl (← inr (← injTerm nc ic x)), true),
        (← inr (← inr (← injTerm nc ic x)), true)]
      if let some ia := ias[ip]! then
        hvPats := hvPats.push (← inr (← inl (← injTerm na ia x)), true)
    | _, _ =>
      wPats := wPats.push (← injTerm n ip x, none)
      huPats := huPats ++ #[(← inl (← injTerm n ip x), true), (← inr (← injTerm n ip x), false)]
    hvPats := hvPats.push (← inl (← inl (← injTerm n ip x)), true)
  let w ← relabelOf A L wPats x
  let w' ← relabelOf L A w'Pats x
  let hw ← rflAt (w'Pats.map fun (q, _) => (q, true)) x
  let hu ← rflAt huPats x
  let hv ← rflAt hvPats x
  `(tactic| (
    refine ACLang.layer_takeover $hpar (ACLang.Unzips.slide $hU _ _ _ _ $w $w' ?_ ?_ ?_)
    · exact $hw
    · exact $hu
    · exact $hv))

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
    | some true => `(ACLang.CIface.Handler.conv ACLang.takeoverInit (ACLang.takeover ACLang.Mode.active $(p.dflt)))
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
  let par ← nestR Ks (fun a b => `(AC.Converter.par $a $b)) (← `(()))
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
      · exact $(← rflAt (k₁.map fun (q, _) => (q, true)) x)
      · exact $(← rflAt (k₂.map fun (q, _) => (q, true)) x)))

/-- **The corruptible protocol**, if some party says `corrupted:`: each corruptible party's engine,
the protocol on the resources below watched (`π.corruptible`), its labels, the proof that it passes
corruptions on, and, with an actively corruptible party, its programmed reading. -/
def genCorruptible (d : ProtocolData) : CommandElabM Unit := do
  let (N, M, ns, parties, refs, ps, HT, x) := (d.N, d.M, d.ns, d.parties, d.refs, d.ps, d.HT, d.x)
  if ps.all (·.corr.isNone) then return
  let mut αcs : Array Term := #[]
  let mut corrupt : Array (Nat × Name) := #[]
  let mut advs : Array Term := #[]
  let mut outsC : Array Term := #[]
  let mut inIfacesC : Array Term := #[]
  -- where each party sits: its parts, as (component, face), and whether it is corruptible
  let mut seats : Array (Array (Nat × Nat) × Bool) := #[]
  -- each party as the programmed reading sees it, and its engine there
  let mut tps : Array TParty := #[]
  let mut αps : Array Term := #[]
  let mut outsP : Array Term := #[]
  let mut customs : Array (Name × Syntax) := #[]
  for h : ip in [0:ps.size] do
    let pd := ps[ip]
    let (p, cn, decl, fields, handlers, parts, outer) :=
      (pd.name, pd.cn, pd.decl, pd.fields, pd.handlers, pd.parts, pd.outer)
    if let some ci := pd.corr then
      if pd.quantum then
        throwErrorAt decl "`{p}` holds quantum data, which a corrupted party cannot leak: its record \
          would copy it"
      let isActive := isActive ci
      let custom := if ci.isOfKind ``AcSpec.corruptCustom then some ci else none
      let m ← if isActive then `(ACLang.Mode.active) else `(ACLang.Mode.passive)
      corrupt := corrupt.push (ip, p)
      let dflt ← dfltFor (← outer.iface) (← outer.leaves)
      let n := Syntax.mkNumLit (toString parts.size)
      let lI ← match custom with
        | none =>
          emit (← `(command|
            /-- The party's engine, corruptible: it passes corruption on to the resources below it. -/
            noncomputable def $(mkIdent (N ++ cn ++ `corruptible)) :=
              ACLang.CIface.Handler.conv (ACLang.corruptInit $(← refTo (ns ++ N ++ cn ++ `init)))
                (ACLang.CIface.Handler.corruptible $m $dflt $n $(← refTo (ns ++ N ++ cn ++ `handler)))))
          `(ACLang.CIface.Handler.leakOf $(← refTo (ns ++ N ++ cn ++ `handler)))
        | some block => do
          -- its own adversary face; once corrupted, its handlers there and its overrides
          let its := block[2]!.getArgs
          for i in its do
            unless i.isOfKind ``AcSpec.handler || i.isOfKind ``AcSpec.ifaceOne || i.isOfKind ``AcSpec.ifaceMany do
              throwErrorAt i "a corrupted party has its own face `E` and handlers; its state is the party's"
          let hs := (its.filter (·.isOfKind ``AcSpec.handler)).map ({ stx := ·, party := p } : _ → Handler)
          let isAdv (h : Handler) := h.stx[1]!.getId.components.head? == some `E
          let fE ← customFace block
          let held := (fE.questions.map fun q => #[q.payload, q.answer]).flatten.filterMap id
          genFace (N ++ cn) M (← instBinders M #[] held block) #[] fE
          let vE ← customView (ns ++ N ++ cn) block
          let overrides := hs.filter (!isAdv ·)
          let (over, _) ← matchHandlers outer overrides true block
          let kept ← handlers.filterM fun h => do
            let (l, _) ← matchHandlers outer #[h] true block
            return !over.any fun (o, _) => l.any (·.1.path == o.path)
          genConv (N ++ cn ++ `corrupted) (.sum parts) outer fields (overrides ++ kept) block
          genConv (N ++ cn ++ `adv) (.sum parts) vE fields (hs.filter isAdv) block (fill := true)
          let dA ← dfltFor (← refTo (ns ++ N ++ cn ++ `E)) (← vE.leaves)
          emit (← `(command|
            /-- The party's engine, corrupted in its own way: it passes corruption on to the
            resources below it. -/
            noncomputable def $(mkIdent (N ++ cn ++ `corruptible)) :=
              ACLang.CIface.Handler.conv (ACLang.customInit $(← refTo (ns ++ N ++ cn ++ `init)))
                (ACLang.CIface.Handler.custom $dA $n $(← refTo (ns ++ N ++ cn ++ `handler))
                  $(← refTo (ns ++ N ++ cn ++ `corrupted ++ `handler))
                  $(← refTo (ns ++ N ++ cn ++ `adv ++ `handler)))))
          customs := customs.push (cn, block)
          refTo (ns ++ N ++ cn ++ `E)
      αcs := αcs.push (← refTo (ns ++ N ++ cn ++ `corruptible))
      let face ← outer.iface
      tps := tps.push { face, active := some isActive, dflt, adv := lI, label := Syntax.mkStrLit p.toString }
      if isActive then
        emit (← `(command|
          /-- The party's engine, programmed: once actively corrupted, its answers are programmed. -/
          noncomputable def $(mkIdent (N ++ cn ++ `programmed)) :=
            ACLang.CIface.Handler.conv (ACLang.programmedInit $(← refTo (ns ++ N ++ cn ++ `init)))
              (ACLang.CIface.Handler.programmed $m $dflt $n $(← refTo (ns ++ N ++ cn ++ `handler)))))
        αps := αps.push (← refTo (ns ++ N ++ cn ++ `programmed))
        outsP := outsP.push (← `((ACLang.CIface.sum (ACLang.CIface.sum (ACLang.CIface.sum
          $(← outer.iface) ACLang.CIface.corruption) (ACLang.CIface.program $(← outer.iface))) $lI).iface))
      else
        αps := αps.push (← refTo (ns ++ N ++ cn ++ `corruptible))
        outsP := outsP.push (← `((ACLang.CIface.sum (ACLang.CIface.sum $(← outer.iface)
          ACLang.CIface.corruption) $lI).iface))
      advs := advs.push (← `(($lI).iface))
      outsC := outsC.push (← `((ACLang.CIface.sum (ACLang.CIface.sum $(← outer.iface)
        ACLang.CIface.corruption) $lI).iface))
      inIfacesC := inIfacesC.push (← `((ACLang.CIface.sum $(← (View.sum parts).iface)
        (ACLang.CIface.corruptions $n)).iface))
    else
      αcs := αcs.push (← refTo (ns ++ N ++ cn))
      outsC := outsC.push (← outer.core)
      let face ← outer.iface
      let u ← `(())
      tps := tps.push { face, active := none, dflt := u, adv := u, label := Syntax.mkStrLit p.toString }
      αps := αps.push (← refTo (ns ++ N ++ cn))
      outsP := outsP.push (← outer.core)
      inIfacesC := inIfacesC.push (← (View.sum parts).core)
    seats := seats.push (pd.where_, pd.corr.isSome)
  -- which honest ports corrupt which party: parties are named, the same name the same party
  let Wc ← nestR (← corrupt.mapM fun _ => `((ACLang.CIface.corruption (C := $M)).iface))
    (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  -- the labels of a watched resource: none on its ports, the party on each corruption port; one
  -- claim's labels of what it builds are the next one's of what it assumes, term for term
  let watchedLabel (ps : Array Name) : CommandElabM Term := do
    let ws ← nestR (← ps.mapM fun p => `(fun _ => some $(Syntax.mkStrLit p.toString)))
      (fun a b => `(Sum.elim $a $b)) (← `(()))
    `(Sum.elim (fun _ => none) $ws)
  emit (← `(command|
    /-- Which honest port corrupts which party. -/
    abbrev $(mkIdent (N ++ `label)) : ($HT ⊕ᵢ $Wc).Port → Option String :=
      $(← watchedLabel (corrupt.map (·.2)))))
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
      let Wk ← nestR (← ws.mapM fun _ => `((ACLang.CIface.corruption (C := $M)).iface))
        (fun a b => `($a ⊕ᵢ $b)) (← `(()))
      `($Hk ⊕ᵢ $Wk))
    (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  let mut altsC : Array (TSyntax ``matchAlt) := #[]
  let mut proofsC : Array (TSyntax ``matchAlt) := #[]
  for h : ip in [0:parties.size] do
    let (where_, c) := seats[ip]!
    if where_.isEmpty then
      let alt ← `(matchAltExpr| | $(← injTerm parties.size ip x) => nomatch $x)
      altsC := altsC.push alt; proofsC := proofsC.push alt
    for h : kk in [0:where_.size] do
      let (k, fi) := where_[kk]
      let nFaces := (refs.toList.getD k default).2.2.1.honest.size
      let watched := !(watchedAt k).isEmpty
      let own ← injTerm where_.size kk x
      let q ← injTerm parties.size ip (← if c then `(Sum.inl $own) else pure own)
      let face ← injTerm nFaces fi x
      let v ← injTerm refs.size k (← if watched then `(Sum.inl $face) else pure face)
      altsC := altsC.push (← `(matchAltExpr| | $q => $v))
      proofsC := proofsC.push (← `(matchAltExpr| | $q => rfl))
      if c then
        -- the party's `kk`-th corruption port: component `k`'s, at this party's face
        let ws := sortNat (watchedAt k)
        let iw := (ws.findIdx? (· == fi)).getD 0
        let qc ← injTerm parties.size ip (← `(Sum.inr $(Syntax.mkNumLit (toString kk))))
        let u ← `(())
        let pc ← injTerm refs.size k (← `(Sum.inr $(← injTerm ws.size iw u)))
        altsC := altsC.push (← `(matchAltExpr| | $qc => $pc))
        proofsC := proofsC.push (← `(matchAltExpr| | $qc => rfl))
  let QC ← nestR inIfacesC (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  let ρinC ← `(({ f := fun $altsC:matchAlt*, hIn := fun $proofsC:matchAlt*, hOut := fun $proofsC:matchAlt* } :
    AC.Relabel $HRc $QC))
  let labelIn ← nestR (← (Array.range refs.size).mapM fun k => do
      let ws := sortNat (watchedAt k)
      if ws.isEmpty then `(fun _ => none) else
      let faces := (refs.toList.getD k default).2.2.1.honest
      watchedLabel (ws.map fun fi => faces[fi]!.name))
    (fun a b => `(Sum.elim $a $b)) (← `(()))
  emit (← `(command|
    /-- Which port below corrupts which party. -/
    abbrev $(mkIdent (N ++ `labelIn)) : ($HRc).Port → Option String := $labelIn))
  -- the corruptible protocol: the parties' outsides regrouped into honest, corruption, adversary
  let parC ← nestR αcs (fun a b => `(AC.Converter.par $a $b)) (← `(()))
  let (fAlts, pAlts) ← regroup parties.size (corrupt.map (·.1)) x
  let P ← nestR outsC (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  let A ← nestR advs (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  emit (← `(command|
    /-- The corruptible protocol, on the resources below watched: each corruptible party's corruption
    port beside the honest ports, its engine's leak beside the others. -/
    noncomputable def $(mkIdent (N ++ `corruptible)) :
        AC.Converter (C := $M) $HRc (($HT ⊕ᵢ $Wc) ⊕ᵢ $A) :=
      AC.Converter.comp (AC.Converter.relay $ρinC) (AC.Converter.comp $parC (AC.Converter.relay
        ({ f := fun $fAlts:matchAlt*, hIn := fun $pAlts:matchAlt*, hOut := fun $pAlts:matchAlt* } :
          AC.Relabel $P (($HT ⊕ᵢ $Wc) ⊕ᵢ $A))))))
  -- it passes corruptions on, and nothing else: party by party, then through the relays
  let pf ← nestR (← (Array.range parties.size).mapM fun ip => do
      let cn := ps[ip]!.cn
      if customs.any (·.1 == cn) then
        `(ACLang.custom_transparent $(Syntax.mkStrLit parties[ip]!.name.toString) _ _ _ _ _ _)
      else if seats[ip]!.2 then
        `(ACLang.corruptible_transparent $(Syntax.mkStrLit parties[ip]!.name.toString) _ _ _ _ _)
      else `(AC.Converter.transparent_none _))
    (fun a b => `(ACLang.transparent_par $a $b)) (← `(()))
  emit (← `(command|
    /-- **The corruptible protocol passes corruptions on**, and nothing else: answering a party's
    corruption port it corrupts that party below, and any other question corrupts nobody. -/
    theorem $(mkIdent (N ++ `transparent)) :
        ($(← refTo (ns ++ N ++ `corruptible))).Transparent $(← refTo (ns ++ N ++ `labelIn))
          (AC.honestLabels $(← refTo (ns ++ N ++ `label)) $A) := by
      refine AC.Converter.Transparent.comp (AC.Converter.transparent_relay _ ?_)
        (AC.Converter.Transparent.comp $pf (AC.Converter.transparent_relay _ ?_))
      · exact fun $proofsC:matchAlt*
      · exact fun $pAlts:matchAlt*))
  -- the programmed reading: the active parties' engines programmed, and `π.takeover` pulled out
  unless tps.any (·.active == some true) do return
  let ℓ ← refTo (ns ++ N ++ `label)
  genTakeover N M tps HT Wc ℓ x
  let Pr ← programsOf M tps
  let parP ← nestR αps (fun a b => `(AC.Converter.par $a $b)) (← `(()))
  let PP ← nestR outsP (fun a b => `($a ⊕ᵢ $b)) (← `(()))
  emit (← `(command|
    /-- The protocol, its active parties' engines programmed: the programs beside the adversary
    faces. -/
    noncomputable def $(mkIdent (N ++ `programmed)) :
        AC.Converter (C := $M) $HRc (($HT ⊕ᵢ $Wc) ⊕ᵢ ($Pr ⊕ᵢ $A)) :=
      AC.Converter.comp (AC.Converter.relay $ρinC) (AC.Converter.comp $parP (AC.Converter.relay
        $(← relabelOf PP (← `(($HT ⊕ᵢ $Wc) ⊕ᵢ ($Pr ⊕ᵢ $A))) (← regroupP tps x) x)))))
  let pf ← layerProof M tps (← `(ACLang.programmed_equiv _ _ _ _ _)) A x
  emit (← `(command|
    /-- **The programmed reading of the protocol is the default one, with the takeover on top.** -/
    theorem $(mkIdent (N ++ `programmed_equiv)) :
        $(← refTo (ns ++ N ++ `programmed)) ≈
          AC.Converter.comp $(← refTo (ns ++ N ++ `corruptible))
            (AC.Converter.act $(← refTo (ns ++ N ++ `takeover)) $A) := by
      $pf:tactic))

end ACLang.Elab
