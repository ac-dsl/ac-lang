/-
# Schemes, and algorithms run with their hash

A signature scheme, its algorithms run by resources and converters: the hash answered lazily from a
table the resource keeps, or by asking a random oracle below.
-/
import ACLang
import ACLangTest.Model.KlPMFEff

open AcSpec ACLang ACLangTest.KlPMF

noncomputable section

namespace ACLangTest.Scheme

model ACLangTest.KlPMF

-- #region scheme
scheme Signature where
  types M PK SK S, and a hash from D to R
  keygen : random (PK × SK)
  sign   : PK -> SK -> M -> random S, asking hash : D => R
  verify : PK -> M -> S -> Bool, asking hash : D => R

resource KEYREG where
  -- Alice holds a registered key pair; Bob and Eve know her public key.
  interface A : KeyPair => Pair (PK × SK)
  interface B : PublicKey => Key PK
  interface E : PublicKey => Key PK
  state (pk, sk) : PK × SK <-$ keygen
  rule pair:             on A.KeyPair do reply A.Pair (pk, sk)
  rule pk (i in {B, E}): on i.PublicKey do reply i.Key pk

resource RO where
  interface A : Hash D => Value R
  interface B : Hash D => Value R
  interface E : Hash D => Value R
  state table : Map D R := empty
  rule hash (i in {A, B, E}):
    on i.Hash x
    do when x not in table: table[x] <-$ uniform R
       reply i.Value table[x]

resource SIGNER where
  -- Signs with its own key, its hash a random oracle kept in its state.
  interface A : Sign M => Signature S
  state (pk, sk) : PK × SK <-$ keygen
  state table : Map D R := empty
  rule sign: on A.Sign m do
    s <- sign pk sk m using table
    reply A.Signature s
-- #endregion

resource SIG where
  interface A : Sign M => Signature (Option S)
  interface B : Verify (M × S) => Verdict Bool
  rule sign: on A.Sign _ do reply A.Signature none
  rule verify: on B.Verify _ do reply B.Verdict false

protocol sig_scheme where
  assumes reg : KEYREG
  assumes ro  : RO
  builds  sig : SIG

  converter alice at A :=
    on out.Sign m =>
      (pk, sk) <- reg.KeyPair
      s <- sign pk sk m using ro
      reply out.Signature (some s)

  converter bob at B :=
    on out.Verify (m, s) =>
      pk <- reg.PublicKey
      ok <- verify pk m s using ro
      reply out.Verdict ok

/-- The signer and the protocol take the scheme's types and the algorithms they run. -/
example := (SIGNER M PK SK S D R keygen sign : AC.Converter (C := KlPMF) _ _)
example := (sig_scheme M PK SK S D R sign verify : AC.Converter (C := KlPMF) _ _)

/-- Signing asks the oracle through the table: a fresh question is answered by a draw, kept. -/
example (m : AcSpec.Map D R) (d : D) (k : R → ACLang.Eff (ACLang.CIface.oracle (C := KlPMF) D R) S)
    (h : m d = none) :
    (ACLang.Eff.ask () d k).lazy (I := ACLang.CIface.empty) m =
      .draw R fun r => (k r).lazy (m.insert d r) := by
  simp [ACLang.Eff.lazy, h]

end ACLangTest.Scheme

end
