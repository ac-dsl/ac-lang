/-
# Pipelines

A pipeline assembles a protocol from claims — in sequence (`;`), side by side (`‖`), on some
components only (`on`), with components renamed (`with`) — and a claim over it is **proved by
construction**: the steps fold into one term of the core's composition theorems, and that term is the
claim's proof. Nothing is assumed beyond the steps' own claims.

`claim c : R -[ p ]-> T` defines

* `c.statement : Prop`: what the fold proves — the composite protocol, the derived simulator, the
  derived errors (each step's at an absorbed distinguisher);
* `c.proof (h₁ : s₁.statement) … : c.statement`: the fold.

| pipeline | proof term |
|---|---|
| `s` | the hypothesis `s.statement` |
| `a ; b` | `seq`, `a` retargeted by `b`'s adapter (`retarget`) |
| `s on [x, …]` | `frame`: the rest of the bundle carried alongside |
| `a ‖ b` | `par` |
| `p with a := b` | `p`, its component `a` named `b` |
| `s ^ n` | `pow`: `n` copies side by side, by induction (plain claims) |

**Joints (S10).** At `a ; b`, what `a` builds is what `b` assumes: the same resources, grouped
alike; names only address components. Composites put their blocking converters in shapes equal to,
but not the same as, the next joint's; `congr_block` restates them, and `sysq` proves the equation.
-/
import ACLang.Lower.Claim
import ACLang.Target.Compose

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- Every pipeline protocol declared so far. -/
initialize pipeExt : SimplePersistentEnvExtension (Name × Syntax) (NameMap Syntax) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, s) => m.insert n s
    addImportedFn := fun arrs => arrs.foldl (fun m a => a.foldl (fun m (n, s) =>
      m.insert n (forImport s)) m) {}
  }

/-- **`protocol p := pipeline`**: recorded, for the claim over it. -/
def elabProtocolPipe (stx : Syntax) : CommandElabM Unit := do
  let n := (← getCurrNamespace) ++ stx[1]!.getId
  modifyEnv (pipeExt.addEntry · (n, stx[3]!))

/-- A declaration recorded by name, found from the current namespace outwards: claims and pipelines
are not constants, so Lean's own name resolution does not find them. -/
def findRecorded {α : Type} (m : NameMap α) (id : Syntax) : CommandElabM (Option (Name × α)) := do
  let ns ← getCurrNamespace
  let cands := (List.range (ns.components.length + 1)).reverse.map fun k =>
    (ns.components.take k).foldl Name.append .anonymous ++ id.getId
  return cands.findSome? fun c => (m.find? c).map (c, ·)

/-! ## Bundles, compared -/

/-- The same resources, grouped alike: names only address components. -/
partial def Comp.same : Comp → Comp → Bool
  | .leaf _ t, .leaf _ t' => synEq t t'
  | .group ps, .group ps' => ps.size == ps'.size && (ps.zip ps').all fun (a, b) => a.same b
  | .pow _ c n, .pow _ c' n' => c.same c' && synEq n n'
  | _, _ => false

partial def Comp.show : Comp → String
  | .leaf n t => s!"{n} : {t.prettyPrint}"
  | .group ps => "[" ++ ", ".intercalate (ps.map Comp.show).toList ++ "]"
  | .pow n c k => s!"{n} : [{c.show}] ^ {k.prettyPrint}"

partial def Comp.rename (a b : Name) : Comp → Comp
  | .leaf n t => .leaf (if n == a then b else n) t
  | .group ps => .group (ps.map (·.rename a b))
  | .pow n c k => .pow (if n == a then b else n) c k

/-- A group of parts, or the part alone. -/
def groupOf (ps : Array Comp) : Comp := if ps.size == 1 then ps[0]! else .group ps

/-! ## The fold -/

/-- A part of a pipeline: its proof, what it assumes and builds, and its assumed-side adapter —
its assumed-side blocking converter is `blocked assumed ; ζ`. -/
structure Part where
  proof : Term
  assumed : Comp
  target : Comp
  zeta : Term
  /-- Against adaptive corruption: that its adversary structure is closed downwards. -/
  adv : Option Term := none
  /-- Against adaptive corruption, a single claim: its corruptible protocol. -/
  protocol : Option Name := none
  /-- Its ideal world is written out, not the target watched: nothing follows it in sequence. -/
  written : Option Name := none

/-- Restate a composite's blocking converters in the shape the next joint needs: the assumed side
`blocked assumed ; ζ`, the target side `blocked target`; equal in `SysQ`, by `sysq`. -/
def normalize (assumed target : Comp) (zeta proof : Term) : CommandElabM Term := do
  `(ACLang.ConstructsAgainst.congr_block $proof
      (βR' := AC.Converter.comp $((← assumed.blocked).1) $zeta) (βF' := $((← target.blocked).1))
      (AC.Converter.q_eq_q.1 (by sysq)) (AC.Converter.q_eq_q.1 (by sysq)))

/-- The steps' claims, in order, each with the hypothesis that stands for it. -/
abbrev Hyps := Array (Name × Ident)

/-- The hypothesis for the claim `c`. -/
def hypFor (hs : Hyps) (c : Name) : CommandElabM (Hyps × Ident) := do
  if let some (_, h) := hs.find? (·.1 == c) then return (hs, h)
  let h := mkIdent (Name.mkSimple s!"h{hs.size + 1}")
  return (hs.push (c, h), h)

mutual

/-- Fold a pipeline, from the bundle it is applied to. -/
partial def fold (hs : Hyps) (bundle : Comp) (p : Syntax) : CommandElabM (Hyps × Part) := do
  match p.getKind with
  | ``AcSpec.pStep => foldStep hs bundle p[0]!
  | ``AcSpec.pSeq =>
    let (hs, a) ← fold hs bundle p[0]!
    if let some c := a.written then
      throwErrorAt p[0]! "`{c}` writes its ideal world out (`ideal for X`): it builds no watched \
        resource for the next step to assume, so nothing follows it with `;`"
    let (hs, b) ← fold hs a.target p[2]!
    match a.adv, b.adv with
    | some da, some db =>
      -- HLM Lemma 3(1): the second step's protocol on the first's real world, the adversary
      -- structures intersected; the second step's blocking restated as `seq` reads it
      let some proto := b.protocol
        | throwErrorAt p[2]! "after `;` against adaptive corruption comes one claim"
      -- S10: a party is corruptible alike on both sides of the joint
      let modes (π : Name) := do
        let some i := (protocolExt.getState (← getEnv)).find? π | return #[]
        return i.corrupt.map fun (q, act, _) => (q, act)
      if let some pa := a.protocol then
        let (ma, mb) := (← modes pa, ← modes proto)
        for (q, act) in ma do
          if let some (_, act') := mb.find? (·.1 == q) then
            unless act == act' do
              throwErrorAt p "S10: `{q}` is corrupted {if act then "actively" else "passively"} \
                by `{pa}` but {if act' then "actively" else "passively"} by `{proto}`"
          else throwErrorAt p "S10: `{q}` is corruptible in `{pa}` but not in `{proto}`"
        for (q, _) in mb do
          unless ma.any (·.1 == q) do
            throwErrorAt p "S10: `{q}` is corruptible in `{proto}` but not in `{pa}`"
      let γ ← `(AC.Converter.comp (AC.Converter.par (ACLang.idle _) (AC.Converter.id _))
        (AC.Converter.comp (AC.Converter.relay (AC.Relabel.leftUnitor _)) $(b.zeta)))
      let mono (h : Term) (sub : Term) : CommandElabM Term :=
        `(AC.AdvConstructs.mono $h (ACLang.adaptive_le _ $sub) (fun _ _ => le_rfl) (fun _ _ => le_rfl))
      let h₁ ← mono a.proof (← `(Set.inter_subset_left))
      let h₂ ← mono (← `(ACLang.AdvConstructs.congr_block $(b.proof)
        (fun _ => AC.Converter.q_eq_q.1 (by sysq)) (fun _ => AC.Converter.Equiv.refl _)))
        (← `(Set.inter_subset_right))
      let dc ← `(ACLang.downClosed_inter $da $db)
      let proof ← `(AC.AdvConstructs.seq (γ := $γ) $dc $(← refTo (proto ++ `transparent)) $h₁ $h₂)
      let part : Part := { proof, assumed := a.assumed, target := b.target, zeta := b.zeta, adv := some dc, protocol := b.protocol }
      return (hs, part)
    | none, none => pure ()
    | _, _ => throwErrorAt p "`;` composes adaptive claims with adaptive claims, plain with plain"
    let zeta ← `(AC.Converter.comp $(a.zeta) $(b.zeta))
    let proof ← normalize a.assumed b.target zeta <| ← `(AC.ConstructsAgainst.seq (𝒟a := Set.univ)
      (𝒟s := Set.univ) (ACLang.ConstructsAgainst.retarget (𝒟a' := Set.univ) $(a.proof) $(b.zeta))
      $(b.proof))
    return (hs, { proof, assumed := a.assumed, target := b.target, zeta })
  | ``AcSpec.pPar =>
    let .group #[x, y] := bundle
      | throwErrorAt p "S10: `‖` applies to a bundle of two parts, here `{bundle.show}`"
    let (hs, a) ← foldStep hs x p[0]!
    let (hs, b) ← foldStep hs y p[2]!
    let (assumed, target) := (Comp.group #[a.assumed, b.assumed], Comp.group #[a.target, b.target])
    let zeta ← `(AC.Converter.par $(a.zeta) $(b.zeta))
    match a.adv, b.adv with
    | some da, some db =>
      -- side by side against both adversary structures: their intersection
      let proof ← `(AC.AdvConstructs.par $da $db $(a.proof) $(b.proof))
      let adv := some (← `(ACLang.downClosed_inter $da $db))
      return (hs, { proof, assumed, target, zeta, adv, written := a.written <|> b.written })
    | none, none => pure ()
    | _, _ => throwErrorAt p "`‖` composes adaptive claims with adaptive claims, plain with plain"
    let proof ← normalize assumed target zeta <| ← `(AC.ConstructsAgainst.par (𝒟a := Set.univ)
      (𝒟s := Set.univ) $(a.proof) $(b.proof))
    return (hs, { proof, assumed, target, zeta })
  | ``AcSpec.pWith =>
    let (hs, a) ← fold hs bundle p[0]!
    return (hs, { a with target := a.target.rename p[2]!.getId p[4]!.getId })
  | _ => throwErrorAt p "unexpected pipeline"

/-- A step: a claim, perhaps `n` times side by side, perhaps on some components only. -/
partial def foldStep (hs : Hyps) (bundle : Comp) (s : Syntax) : CommandElabM (Hyps × Part) := do
  let s := if s.isOfKind ``AcSpec.pStep then s[0]! else s
  let some (c, rStx, tStx, kind) ← findRecorded (claimExt.getState (← getEnv)) s[0]!
    | throwErrorAt s[0]! "`{s[0]!.getId}` is not a claim"
  if kind == .other then
    throwErrorAt s[0]! "`{c}` is against a static or UC adversary, which does not compose: \
      a pipeline composes CC-adaptive claims (`against adaptive`)"
  let (adv, protocol) ← match kind with
    | .adaptive π | .written π => pure (some (← `(ACLang.downClosed_downClosure _)),
        if π.isAnonymous then none else some π)
    | _ => pure (none, none)
  let written := if kind matches .written _ then some c else none
  let assumed ← readRes rStx
  let target ← readComp tStx
  let (hs, h) ← hypFor hs c
  let zeta ← refTo (c ++ `zeta)
  -- `n` copies: the assumed side's blocking restated, copies of a stack being stacks of copies
  let (h, assumed, target, zeta) ← match optGroup s[1]! with
    | none => pure ((h : Term), assumed, target, zeta)
    | some p =>
      if adv.isSome then
        throwErrorAt p "`^` composes plain claims: the copies of a party would need names of their own"
      let n : Term := ⟨p[1]!⟩
      let h ← `(ACLang.ConstructsAgainst.congr_block (AC.ConstructsAgainst.pow $h $n)
        (βR' := AC.Converter.comp (AC.Converter.pow $((← assumed.blocked).1) $n) (AC.Converter.pow $zeta $n))
        (AC.Converter.pow_comp _ _ _) (AC.Converter.Equiv.refl _))
      pure (h, .pow `_ assumed n, .pow `_ target n, ← `(AC.Converter.pow $zeta $n))
  match optGroup s[2]! with
  | none =>
    unless assumed.same bundle do
      throwErrorAt s "S10: `{c}` assumes `{assumed.show}`, here `{bundle.show}`"
    return (hs, { proof := h, assumed, target, zeta, adv, protocol, written })
  | some on =>
    -- the step applies to the bundle's first part; the rest is carried alongside
    let o := on[1]!
    let sel := if o.isOfKind ``AcSpec.onMany then (o.getArg 1).getSepArgs.map (·.getId)
      else #[(o.getArg 0).getId]
    let .group ps := bundle | throwErrorAt on "S10: `on` applies to part of a bundle"
    let first := ps[0]!
    let rest := groupOf (ps.extract 1 ps.size)
    unless (first.leaves.map (·.1)) == sel do
      throwErrorAt on "S10: `on` names the bundle's first part, here `{first.show}`"
    unless assumed.same first do
      throwErrorAt s "S10: `{c}` assumes `{assumed.show}`, here `{first.show}`"
    let (βW, _, Zw) ← rest.blocked
    let (assumed, target) := (Comp.group #[assumed, rest], Comp.group #[target, rest])
    let zeta ← `(AC.Converter.par $zeta (AC.Converter.id $Zw))
    if let some d := adv then
      let proof ← `(AC.AdvConstructs.frame $d $h $(← rest.world) $βW)
      return (hs, { proof, assumed, target, zeta, adv, written })
    let proof ← normalize assumed target zeta <| ← `(AC.ConstructsAgainst.frame (𝒟a := Set.univ)
      (𝒟s := Set.univ) $h $(← rest.world) $βW)
    return (hs, { proof, assumed, target, zeta })

end

/-! ## Claims over pipelines -/

/-- **Elaborate `claim c : R -[ p ]-> T`**, for a pipeline protocol `p`. -/
def elabClaimPipe (stx : Syntax) : CommandElabM Unit := do
  let N := stx[1]!.getId
  let ns ← getCurrNamespace
  if stx[8]!.getNumArgs > 0 then
    throwErrorAt stx[8]! "a pipeline's adversary is its steps': their adversary structures, \
      intersected; drop `against`"
  let some (_, pipe) ← findRecorded (pipeExt.getState (← getEnv)) stx[5]!
    | throwErrorAt stx[5]! "`{stx[5]!.getId}` is not a pipeline: a claim over a protocol declares its simulator"
  let bundle ← readRes stx[3]!
  let (hs, part) ← fold #[] bundle pipe
  let tComp := stx[7]!
  let target ← readComp tComp
  unless part.target.same target do
    throwErrorAt tComp "S10: the pipeline builds `{part.target.show}`"
  let hyps ← hs.mapM fun (c, h) => do `(bracketedBinderF| ($h : $(← refTo (c ++ `statement))))
  let conj ← nestR (← hs.mapM fun (c, _) => refTo (c ++ `statement)) (fun a b => `($a ∧ $b)) (← `(True))
  let hsV ← fresh
  -- the hypotheses, projected out of their conjunction
  let mut lets : Array (TSyntax ``letDecl) := #[]
  for h : i in [0:hs.size] do
    let mut e : Term := hsV
    for _ in [0:i] do e ← `(($e).2)
    if i + 1 < hs.size then e ← `(($e).1)
    lets := lets.push (← `(letDecl| $(hs[i].2):ident := $e))
  let body ← lets.foldrM (fun l b => `(let $l:letDecl; $b)) part.proof
  emit (← `(command|
    /-- The claim's statement: what composing its steps proves. -/
    noncomputable def $(mkIdent (N ++ `statement)) : Prop := ACLang.concl fun $hsV:ident : $conj => $body))
  let args ← hs.mapM fun (_, h) => pure (h : Term)
  let tuple ← nestR args (fun a b => `(⟨$a, $b⟩)) (← `(trivial))
  emit (← `(command|
    /-- **Proved by construction**, from the steps' claims. -/
    theorem $(mkIdent (N ++ `proof)) $hyps* : $(← refTo (ns ++ N ++ `statement)) :=
      (fun $hsV:ident : $conj => $body) $tuple))
  emit (← `(command| noncomputable def $(mkIdent (N ++ `zeta)) := $(part.zeta)))
  modifyEnv (claimExt.addEntry · (ns ++ N, stx[3]!, tComp,
    if part.written.isSome then .written .anonymous
    else if part.adv.isSome then .adaptive .anonymous else .plain))

end ACLang.Elab
