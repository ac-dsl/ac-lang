/-
# Every form of the grammar parses

The whole corpus, including the corruption forms, against elaborators that accept anything: this
tests the grammar alone. (The stubs are scoped, so they are active only here.)
-/
import ACLang.Syntax

namespace ACLangTest.Grammar

open Lean Elab Command

/-- Accept a command without elaborating it. -/
@[scoped command_elab AcSpec.acResource, scoped command_elab AcSpec.acResourceWith,
  scoped command_elab AcSpec.acSystem, scoped command_elab AcSpec.acScheme,
  scoped command_elab AcSpec.acSchemeUse, scoped command_elab AcSpec.acProtocol,
  scoped command_elab AcSpec.acBlocking, scoped command_elab AcSpec.acBlockingSkip,
  scoped command_elab AcSpec.acAssumption, scoped command_elab AcSpec.acClaim,
  scoped command_elab AcSpec.acProtocolPipe, scoped command_elab AcSpec.acClaimPipe]
def accept : CommandElab := fun _ => pure ()

end ACLangTest.Grammar

open AcSpec ACLangTest.Grammar

scheme Signature where
  types M PK SK S, and a hash from D to R
  keygen : random (PK × SK)
  sign   : PK -> SK -> M -> random S, asking hash : D => R
  verify : PK -> M -> S -> Bool, asking hash : D => R

scheme Signature

resource WIRE (T : Type) where
  -- An insecure wire.
  interface A : Put T => Done
  interface B : Take => Got (Option T)
  interface E
    Read     => Wire (List T)
    Inject T => Done
  state wire  : List T := []
  state inbox : List T := []
  rule put:    on A.Put x do wire := wire push x
                             reply A.Done
  rule read:   on E.Read do reply E.Wire wire
  rule inject: on E.Inject x do inbox := inbox push x
                                reply E.Done
  rule take:
    on B.Take
    do when inbox is empty: reply B.Got none
       let x := inbox head
       inbox := inbox tail
       reply B.Got (some x)

resource RO (D R : Type) where
  interface A : Hash D => Value R
  interface E : Hash D => Value R
  state table : Map D R := empty
  rule hash (i in {A, E}):
    on i.Hash x
    do when x not in table: table[x] <-$ uniform R
       reply i.Value table[x]

resource SIGIDEAL := SIGREAL with
  rule valid:
    on G.Valid (m, s)
    do ok <- verify pk m s using table
       reply G.Verdict (ok and m in signed)

resource RELAYED := relay on [ ch : QCHAN 2 ]

blocking quiet (M : Type) for E of CHANNEL M :=
  interface out : Flush => Done
  state n : Nat := 0
  on out.Flush =>
    ms <- E.Read
    let next := ms at n
    when next is none: reply out.Done
    E.Deliver (next value)
    n := n + 1
    reply out.Done

blocking idle_oracle (D R : Type) for E of RO D R := skip

assumption euf : eps := SIGREAL ~[eps] SIGIDEAL

protocol authenticate where
  assumes sig  : SIG
  assumes wire : WIRE (M × S)
  builds  chan : CHANNEL M

  converter alice at A :=
    on out.Send m =>
      s <- sig.Sign m
      wire.Put (m, s)
      reply out.Sent
    corrupted: active

  converter bob at B :=
    on out.Receive =>
      x <- wire.Take
      when x is none: reply out.Got none
      let (m, s) := x value
      ok <- sig.Verify (m, s)
      when not ok: reply out.Got none
      reply out.Got (some m)
    corrupted:
      interface eve : Peek => Seen Nat
      on eve.Peek => reply eve.Seen 0

claim sig_scheme_secure :
  [ reg : KEYREG, ro : RO D R ]  -[ sig_scheme, eps via rho ]->  sig : SIG available within eps via rhoA
where
  simulator sim :=
    on out.ro.Hash x => y <- sig.Hash x
                        reply out.ro.Value y
  reduction rho to [ game : SIGREAL ] :=
    on out.A.Sign m => s <- game.Sign m
                       reply out.A.Signature s

claim authenticate_secure :
  [ sig : SIG, wire : WIRE (M × S) ]  -[ authenticate, 0 ]->  chan : CHANNEL M
  against adaptive { {}, {A}, {B} }
where
  simulator sim for X :=
    state shown : List (M × S) := []
    on out.wire.Read =>
      ms <- chan.Read
      when A ∉ X: reply out.wire.Wire []
      reply out.wire.Wire shown
  ideal for X := CHANNEL M

claim static_secure : [ sig : SIG ] -[ authenticate, (1 / 2) ]-> chan : CHANNEL M
  against static { {A} }
where
  simulator sim for X := skip

claim bb84_secure : [ qc : QCHAN n ] -[ bb84, 0 ]-> key : KEY ℓ
where
  simulator sim uses [ copy : QCHAN n ] :=
    on out.qc.Take => q <- copy.Take
                      reply out.qc.Taken q

protocol sign_then_verify := sig_scheme_secure on [reg, ro] ; authenticate_secure

protocol many := relay_secure ^ t ; back_secure on c with chime := c

protocol both := relay_secure || relay_secure

claim sign_then_verify_secure :
  [ [ reg : KEYREG, ro : RO D R ], wire : WIRE (M × S) ]  -[ sign_then_verify ]->  chan : CHANNEL M

claim many_secure : [ bells : BELL ^ t ] -[ many ]-> chimes : CHIME ^ t against uc { {}, {A} }
