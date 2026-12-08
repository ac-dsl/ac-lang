/-
# Protocols

`protocol π where …` gives one converter per party, each from the faces at that party of what the
protocol assumes to the face at that party of what it builds — a local protocol — and the protocol,
their side by side, the assumed resources' ports regrouped by party. What it learnt about its parties
(`ProtocolData`) is what `ACLang.Adaptive` makes a corruptible protocol from, when some party says
`corrupted:`.
-/
import ACLang.Elab.Dispatch

namespace ACLang.Elab

open Lean Elab Command Lean.Parser.Term

/-- What a protocol assumes and builds, and its corruptible parties: each one's name, whether it is
actively corrupted, and its converter's name. -/
structure ProtoInfo where
  /-- The assumed components: each one's name and syntax. -/
  comps : Array (Name × Syntax)
  /-- What it builds. -/
  target : Syntax
  /-- Its corruptible parties: name, whether actively corrupted, and converter. -/
  corrupt : Array (Name × Bool × Name)
  /-- The parties corrupted in their own way, by converter: their `corrupted:` block. -/
  custom : Array (Name × Syntax) := #[]
deriving Inhabited

/-- Every protocol declared so far. -/
initialize protocolExt : Registry ProtoInfo ← mkRegistry fun i =>
  { i with comps := i.comps.map fun (c, t) => (c, forImport t), target := forImport i.target,
           custom := i.custom.map fun (c, t) => (c, forImport t) }

/-- A party of a protocol: its converter, its state and handlers, what it says once corrupted, the faces
it sits at (as parts, and as positions among the components and their faces), and the face it
answers. -/
structure PartyData where
  /-- The party's name. -/
  name : Name
  /-- Its converter's name. -/
  cn : Name
  /-- Its declaration. -/
  decl : Syntax
  /-- Its state fields. -/
  fields : Array Field
  /-- Its handlers. -/
  handlers : Array Handler
  /-- What it says once corrupted, if anything. -/
  corr : Option Syntax
  /-- The faces it sits at, as parts. -/
  parts : Array (Name × View)
  /-- Their positions among the components and their faces. -/
  where_ : Array (Nat × Nat)
  /-- The face it answers. -/
  outer : View
  /-- Whether its converter holds quantum data. -/
  quantum : Bool
deriving Inhabited

/-- A protocol, as its elaboration left it. -/
structure ProtocolData where
  /-- The protocol's name. -/
  N : Name
  /-- Its model. -/
  M : Term
  /-- Its namespace. -/
  ns : Name
  /-- The parties' faces. -/
  parties : Array Face
  /-- Each assumed component: its name, the resource it is, that resource's items, and its arguments. -/
  refs : Array (Name × Name × Items × Array Syntax × Array Term)
  /-- The parties. -/
  ps : Array PartyData
  /-- The honest face of what the protocol builds, as a term. -/
  HT : Term
  /-- The variable the regrouping of ports binds. -/
  x : Ident

/-- Component `k`'s face `fi`, or (`corr`) its corruption port. -/
def faceKey (k fi : Nat) (corr : Bool := false) : Name := .mkNum (.mkNum (if corr then `c else `f) k) fi

/-- Component `k`'s honest ports: its faces. -/
def resLay (k : Nat) (it : Items) : Lay := .sum ((Array.range it.honest.size).map (.part <| faceKey k ·))

/-- A party's inside: the faces it sits at. -/
def PartyData.inside (pd : PartyData) : Lay := .sum (pd.where_.map fun (k, fi) => .part (faceKey k fi))

/-- Does a `corrupted:` item say `active`? -/
def isActive (ci : Syntax) : Bool :=
  ci.isOfKind ``AcSpec.corruptPreset &&
    (let w := ci.getArg 2; let w := if w.isAtom then w else w.getArg 0; w.getAtomVal == "active")

/-- **Elaborate `protocol π where …`**: one converter per party, each from the faces at that party
of what the protocol assumes to the face at that party of what it builds — a local protocol. They
run side by side, the assumed resources' ports regrouped by party:

`π := relay ρin ; (π.alice ‖ π.bob ‖ …) ; relay ρout : Converter HR HT`. -/
def elabProtocol (stx : Syntax) : CommandElabM ProtocolData := do
  let N := stx[1]!.getId
  let ns ← getCurrNamespace
  let M ← model
  let mut comps : Array (Name × Syntax) := #[]
  let mut built : Option Syntax := none
  let mut convs : Array (Name × Name × Syntax) := #[]
  for it in stx[3]!.getArgs do
    match it.getKind with
    | ``AcSpec.assumes => let c := it[1]!; comps := comps.push (c[0]!.getId, c[2]!)
    | ``AcSpec.builds => let c := it[1]!; built := some c[2]!
    | ``AcSpec.convDecl => convs := convs.push (it[3]!.getId, it[1]!.getId, it)
    | _ => throwErrorAt it "unexpected item"
  let some tStx := built | throwErrorAt stx "a protocol `builds` one resource"
  if comps.isEmpty then throwErrorAt stx "a protocol `assumes` at least one resource"
  let (tc, tIt, _, tArgs) ← resRef tStx
  let parties := tIt.honest
  let refs ← comps.mapM fun (n, t) => return (n, ← resRef t)
  for (p, _, it) in convs do
    unless parties.any (·.name == p) do
      throwErrorAt it "`{tc}` has no face `{p}` for a converter to sit at"
  let x ← fresh
  let mut αs : Array Term := #[]
  let mut inIfaces : Array Term := #[]
  let mut ps : Array PartyData := #[]
  for h : ip in [0:parties.size] do
    let p := parties[ip].name
    let some (_, cn, decl) := convs.find? (·.1 == p)
      | throwErrorAt stx "no converter sits at `{p}`"
    -- the converter's state and handlers
    let mut fields : Array Field := #[]
    let mut handlers : Array Handler := #[]
    let mut helpers : Array Syntax := #[]
    let mut corr : Option Syntax := none
    for ci in decl[5]!.getArgs do
      match ci.getKind with
      | ``AcSpec.handler => handlers := handlers.push { stx := ci, party := p }
      | ``AcSpec.helperDecl => helpers := helpers.push ci
      | ``AcSpec.stateDef | ``AcSpec.stateDraw => fields := fields ++ (← readItems #[ci]).fields
      | ``AcSpec.corruptPreset | ``AcSpec.corruptCustom => corr := some ci
      | _ => throwErrorAt ci "a converter holds state and handlers"
    -- its inside: the faces at `p` of what the protocol assumes; its outside: the target's
    let mut parts : Array (Name × View) := #[]
    let mut where_ : Array (Nat × Nat) := #[]
    for h : k in [0:refs.size] do
      let (n, (c, it, _, args)) := refs[k]
      if let some fi := it.honest.findIdx? (·.name == p) then
        parts := parts.push (n, ← faceView c it.honest[fi]! args)
        where_ := where_.push (k, fi)
    let outer ← faceView tc parties[ip] tArgs
    genConv (N ++ cn) (.sum parts) outer fields handlers decl (helpers := helpers)
    αs := αs.push (← refTo (ns ++ N ++ cn))
    inIfaces := inIfaces.push (← (View.sum parts).core)
    ps := ps.push { name := p, cn, decl, fields, handlers, corr, parts, where_, outer,
                    quantum := ← isQuantumConv (.sum parts) outer fields }
  let HR ← sumI (← refs.mapM fun (_, (c, _, _, args)) => do `(($(← refTo (c ++ `H) args)).iface))
  -- the regrouping: party `p`'s `kk`-th part is component `k`'s face `fi`
  let ρin ← Lay.relabel HR (← sumI inIfaces) (.sum (refs.mapIdx fun k r => resLay k r.2.2.1))
    (.sum (ps.map (·.inside))) x
  let outs ← sumI (← parties.mapM fun f => do `(($(← refTo (tc ++ f.name) tArgs)).iface))
  let HT ← `(($(← refTo (tc ++ `H) tArgs)).iface)
  emit (← `(command|
    /-- The protocol: its parties' converters side by side, the ports regrouped by party. -/
    noncomputable def $(mkIdent N) : AC.Converter (C := $M) $HR $HT :=
      $(← between ρin (← parI αs) (← relabelId outs HT))))
  let corrupt := ps.filterMap fun d => d.corr.map fun ci => (d.name, isActive ci, d.cn)
  let custom := ps.filterMap fun d => d.corr.bind fun ci =>
    if ci.isOfKind ``AcSpec.corruptCustom then some (d.cn, ci) else none
  modifyEnv (protocolExt.addEntry · (ns ++ N, { comps, target := tStx, corrupt, custom }))
  return { N, M, ns, parties, refs, ps, HT, x }

end ACLang.Elab
