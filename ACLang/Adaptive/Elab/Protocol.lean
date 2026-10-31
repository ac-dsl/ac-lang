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

/-! ## Layers

A protocol's engines, and an ideal world's watched faces, form a **layer**: converters side by side,
their outsides regrouped into the honest ports, the corruption ports and the adversary faces.
`ACLang.Adaptive.Takeover` reads active corruption a second way, the adversary programming a
corrupted party's answers: the programmed layer is the default one followed by one converter,
`π.takeover`, on the honest ports. -/

/-- A party of a layer. -/
structure TParty where
  /-- The party's face of what is built. -/
  face : Term
  /-- `none` if it is not corruptible; else whether actively. -/
  active : Option Bool
  /-- Its answers once actively corrupted. -/
  dflt : Term
  /-- Its adversary face, if it is corruptible. -/
  adv : Term
  /-- Its name, as a label. -/
  label : Term
deriving Inhabited

/-- The parts `k` of the parties `f` holds of, side by side. -/
def partsOf (ps : Array TParty) (f : TParty → Bool) (k : Name) : Lay :=
  .sum ((ps.zipIdx.filter (f ·.1)).map (Lay.idx k ·.2))

/-- Whether the party can be corrupted at all: it has a corruption mode. -/
def TParty.corrupt (p : TParty) : Bool := p.active.isSome
/-- Whether the party is *actively* corrupted: once corrupted, its answers are programmed. -/
def TParty.programs (p : TParty) : Bool := p.active == some true

/-- Party `i`'s face and corruption port. -/
def ownCorr (i : Nat) : Lay := .sum #[.idx `own i, .idx `corr i]

/-- Party `i`'s outside in a layer: its face, and, if it is corruptible, its corruption port, its
program (if `prog` and it is active) and its adversary face. -/
def TParty.out (p : TParty) (i : Nat) (prog : Bool) : Lay :=
  if !p.corrupt then .idx `own i else
  .sum #[if prog && p.programs then .sum #[ownCorr i, .idx `prog i] else ownCorr i, .idx `adv i]

/-- The honest ports, then the corruption ports. -/
def honestLay (ps : Array TParty) : Lay := .sum #[partsOf ps (fun _ => true) `own, partsOf ps (·.corrupt) `corr]

/-- **A layer's regrouping**, from its parties' outsides `P` to `Q`: the honest ports, the corruption
ports, then (if `prog`) the programs, and the adversary faces. -/
def regroup (ps : Array TParty) (prog : Bool) (P Q : Term) (x : Ident) : CommandElabM Term := do
  let A := partsOf ps (·.corrupt) `adv
  Lay.relabel P Q (.sum (ps.zipIdx.map fun (p, i) => p.out i prog))
    (.sum #[honestLay ps, if prog then .sum #[partsOf ps (·.programs) `prog, A] else A]) x

/-- The programs of the active parties. -/
def programsOf (M : Term) (ps : Array TParty) : CommandElabM Term := do
  let progs ← (ps.filter (·.programs)).mapM fun p => `((ACLang.CIface.program $(p.face)).iface)
  nestR progs (fun a b => `($a ⊕ᵢ $b)) (← `((AC.Interface.empty (C := $M))))

/-- **The programmed layer is the default one followed by `π.takeover`**: the proof, given each
party's equation (`leafEq`, for the active ones) and its adversary faces `A`. -/
def layerProof (M : Term) (ps : Array TParty) (leafEq : Term) (A : Term) (x : Ident) :
    CommandElabM (TSyntax `tactic) := do
  let hpar ← nestR (← ps.mapM fun p => if p.programs then pure leafEq
      else `(ACLang.equiv_comp_id _)) (fun a b => `(ACLang.par_comp_equiv $a $b)) (← `(()))
  let hU ← nestR (← ps.mapM fun p => match p.active with
      | some true => `(ACLang.unzips_beside _ _ _)
      | some false => `(ACLang.unzips_id (ACLang.CIface.sumRelabel _ _) (ACLang.CIface.sumRelabel' _ _)
          (fun _ => rfl))
      | none => `(ACLang.unzips_self _)) (fun a b => `(ACLang.Unzips.par $a $b)) (← `(()))
  -- the adversary faces, a part for every party, matched with the corruptible parties' alone
  let L ← sumI (← ps.mapM fun p => if p.corrupt then `(($(p.adv)).iface)
      else `((AC.Interface.empty (C := $M))))
  let (lA, lL) := (partsOf ps (·.corrupt) `adv,
    Lay.sum (ps.zipIdx.map fun (p, i) => if p.corrupt then .idx `adv i else .sum #[]))
  `(tactic| (
    refine ACLang.layer_takeover $hpar (ACLang.Unzips.slide $hU _ _ _ _ $(← Lay.relabel A L lA lL x)
      $(← Lay.relabel L A lL lA x) ?_ ?_ ?_)
    all_goals ports_rfl))

/-- **`π.takeover`**: each active party's `κ`, on its face and corruption port of the honest ports
`HT ⊕ Wc`, the programs beside; and the proof that it passes corruptions on. -/
def genTakeover (N : Name) (M : Term) (ps : Array TParty) (HT Wc : Term) (ℓ : Term) (x : Ident) :
    CommandElabM Unit := do
  let P ← programsOf M ps
  let corr (f : Term) := `(ACLang.CIface.sum $f ACLang.CIface.corruption)
  let Ks ← ps.mapM fun p => match p.active with
    | some true => `(ACLang.CIface.Handler.conv ACLang.takeoverInit (ACLang.takeover true $(p.dflt)))
    | some false => do `(AC.Converter.id ($(← corr p.face)).iface)
    | none => `(AC.Converter.id ($(p.face)).iface)
  let dom ← sumI (← ps.mapM fun p => if p.corrupt then do `(($(← corr p.face)).iface)
      else `(($(p.face)).iface))
  let cod ← sumI (← ps.mapM fun p => match p.active with
      | some true => do `((ACLang.CIface.sum $(← corr p.face) (ACLang.CIface.program $(p.face))).iface)
      | some false => do `(($(← corr p.face)).iface)
      | none => `(($(p.face)).iface))
  let at_ (f : TParty → Nat → Lay) := Lay.sum (ps.zipIdx.map fun (p, i) => f p i)
  let HU ← `($HT ⊕ᵢ $Wc)
  let k₁ ← Lay.relabel HU dom (honestLay ps) (at_ fun p i => if p.corrupt then ownCorr i else .idx `own i) x
  let k₂ ← Lay.relabel cod (← `($HU ⊕ᵢ $P)) (at_ fun p i => match p.out i true with
      | .sum #[o, _] => o | o => o) (.sum #[honestLay ps, partsOf ps (·.programs) `prog]) x
  emit (← `(command|
    /-- **The takeover**: once a party is actively corrupted, its answers are the ones programmed. -/
    noncomputable def $(mkIdent (N ++ `takeover)) : AC.Converter (C := $M) $HU ($HU ⊕ᵢ $P) :=
      $(← between k₁ (← parI Ks) k₂)))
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
  /-- The party's engine, as a converter term. -/
  conv : Term
  /-- Its outside: the face it answers. -/
  out : Term
  /-- Its inside: the faces it asks. -/
  inside : Term
  /-- Its adversary face, when it is corrupted in its own way. -/
  adv : Option Term
  /-- Its corruption mode. -/
  tp : TParty
  /-- Its converter in the programmed reading. -/
  convP : Term
  /-- Its outside in the programmed reading. -/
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
  let (N, M, ns, refs, ps, HT, x) := (d.N, d.M, d.ns, d.refs, d.ps, d.HT, d.x)
  if ps.all (·.corr.isNone) then return
  let es ← ps.mapM (genEngine d)
  let corrupt := (Array.range ps.size).filter (ps[·]!.corr.isSome)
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
  let watchedAt (k : Nat) : Array Nat := ((ps.filter (·.corr.isSome)).filterMap fun pd =>
    (pd.where_.find? (·.1 == k)).map (·.2)).qsort (· < ·)
  let HRc ← sumI (← (Array.range refs.size).mapM fun k => do
      let (_, (c, _, _, args)) := refs[k]!
      let Hk ← `(($(← refTo (c ++ `H) args)).iface)
      let ws := watchedAt k
      if ws.isEmpty then return Hk
      `($Hk ⊕ᵢ $(← corrPorts M ws.size)))
  let u ← `(())
  let src := Lay.sum (refs.mapIdx fun k r => let ws := watchedAt k
    if ws.isEmpty then resLay k r.2.2.1 else
    .sum #[resLay k r.2.2.1, .sum (ws.map fun fi => .part (faceKey k fi true) u)])
  let dst := Lay.sum (ps.map fun pd => if pd.corr.isNone then pd.inside else
    .sum #[pd.inside, .alt (pd.where_.zipIdx.map fun ((k, fi), kk) =>
      .part (faceKey k fi true) (Syntax.mkNumLit (toString kk)))])
  let QC ← sumI (es.map (·.inside))
  let ρinC ← Lay.relabel HRc QC src dst x
  let labelIn ← elimI (← (Array.range refs.size).mapM fun k => do
      let ws := watchedAt k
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
      $(← between ρinC parC (← regroup tps false P (← `(($HT ⊕ᵢ $Wc) ⊕ᵢ $A)) x))))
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
  unless tps.any (·.programs) do return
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
      $(← between ρinC parP (← regroup tps true PP (← `(($HT ⊕ᵢ $Wc) ⊕ᵢ ($Pr ⊕ᵢ $A))) x))))
  let pf ← layerProof M tps (← `(ACLang.engineP_equiv _ _ _ _ _ _)) A x
  emit (← `(command|
    /-- **The programmed reading of the protocol is the default one, with the takeover on top.** -/
    theorem $(mkIdent (N ++ `programmed_equiv)) :
        $(← refTo (ns ++ N ++ `programmed)) ≈
          AC.Converter.comp $(← refTo (ns ++ N ++ `corruptible))
            (AC.Converter.act $(← refTo (ns ++ N ++ `takeover)) $A) := by
      $pf:tactic))

end ACLang.Elab
