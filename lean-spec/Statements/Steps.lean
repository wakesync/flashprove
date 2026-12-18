-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Honest
import Statements.SoundOnRequests
import Statements.Stable
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The key check for index keys.** An index key _passes the key check_ at a batch layout if it passes its check for the batch layout's index (`PublicIndex.check`), should there be one. -/
def HolographicProtocol.keyPasses (P : HolographicProtocol)
    (p : P.BatchLayout) (key : IndexKey) : DeterministicAlgorithm Bool :=
  decides (α := Unit) do
    let string ← P.drawString
    (P.index p).elim (pure ()) (·.check string key)

/-! **The key check for encodings.** An index key _passes the key check_ of an encoding if it passes its check for the encoding (`Encoding.checkKey`). -/
def Encoding.keyPasses {Secret : Type} (S : Encoding Secret)
    (key : IndexKey) : DeterministicAlgorithm Bool :=
  decides (S.checkKey key)

/-! **The commit verifier.** A _commitment with header_ is a digest and a byte string, the header. The verifier for commit proofs, or for link proofs, takes a commitment with header, a proof, an index key, which it doesn't check, and the algorithm that draws $\Sigma$. It accepts if header and proof form a proof string that passes its check with this header (`Encoding.checkString`). -/
def Encoding.verify {Secret : Type} (S : Encoding Secret)
    (ofSafeguard linking : Bool)
    (drawString : DeterministicAlgorithm (List Bytes))
    (key : IndexKey) (cm : Commitment × Bytes) (proof : Bytes) :
    DeterministicAlgorithm Bool :=
  let (C, head) := cm
  decides (α := Unit) do
    let (read, _) ← S.checkString ofSafeguard linking (← drawString) key
      C (head ++ proof)
    guard (read = head)

/-! **The commitment scheme of an encoding.** An encoding (`Encoding`), the bit that says which secret it is for, and the algorithm that draws $\Sigma$ give a commitment scheme. Its commit keys are index keys. An opening is the randomness from which the digest is computed (`Encoding.commit`), under the proof-of-work fallback. The test of an opening reads neither key nor header. The commit verifier is `Encoding.verify`. -/
def Encoding.scheme {Secret : Type} (S : Encoding Secret)
    (ofSafeguard : Bool)
    (drawString : DeterministicAlgorithm (List Bytes)) :
    CommitmentScheme Secret IndexKey (Commitment × Bytes) Bytes where
  Opening := S.EncodingRandomness × Salts
  opens := fun _ (digest, _) secret opening => decides (α := Unit) do
    guard ((← S.commit ofSafeguard (← drawString) secret opening) = digest)
  verify := S.verify ofSafeguard (linking := false) drawString

/-! **Header and proof of a proof string.** A commit string or a link proof for a digest is split into the commitment with header and the proof after the header (`Encoding.readProof`). -/
def Encoding.split {Secret : Type} (S : Encoding Secret)
    (C : Commitment) (proofString : Bytes) :
    (Commitment × Bytes) × Bytes :=
  let length := 98 + S.answerLength
  ((C, proofString.take length), proofString.drop length)

/-! **Key generation.** Under the proof-of-work fallback, this algorithm commits to the indices of the batch layouts (`HolographicProtocol.indexer`) and of both encodings (`Encoding.indexer`). It returns the index keys of the encodings and the committed index of each batch layout. The former are also called commit keys. -/
def HolographicProtocol.makeKeys (P : HolographicProtocol) :
    DeterministicAlgorithm
      (ForBoth IndexKey × (P.BatchLayout → CommittedIndex)) :=
  DeterministicAlgorithm.underOverride workFallback do
    let made ← P.indexer
    let first ← P.weights.indexer
    let second ← P.safeguard.indexer
    pure ((first.key, second.key), made)

/-! **Passing commit strings.** A commit string _passes_ for a digest if it comes with a commit key that passes the key check (`Encoding.keyPasses`), and the commit verifier accepts it under this key (`Encoding.split`, `Encoding.verify`). -/
def Encoding.passes {Secret : Type} (S : Encoding Secret)
    (ofSafeguard : Bool)
    (drawString : DeterministicAlgorithm (List Bytes))
    (C : Commitment) (x : IndexKey × Bytes) :
    DeterministicAlgorithm Bool := do
  let (key, proofString) := x
  let (cm, π) := S.split C proofString
  pure ((← S.keyPasses key) &&
    (← S.verify ofSafeguard (linking := false) drawString key cm π))

end Statements
