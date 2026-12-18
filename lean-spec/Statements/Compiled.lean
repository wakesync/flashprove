-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Digests
import Statements.ProgramFiles
import Statements.SpecRelation
import Statements.Steps
import AsPublished.Cut
import AsPublished.MoreStatements
import KL.Entry
import KL.EvalOuter
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {D : Type}

/-! **The proof of a request.** The _proof of a request_ consists of a working-copy string for each commitment (`checkCopy`), a batch string, a client string (`ProofStrings`), and the opening of the safeguard bits. -/
structure RequestProof where
  (copy copy' batch slotString opening : Bytes)

/-! **The verifier of a request.** The verifier is given a batch layout and an index key, which it doesn't check (`IndexKey`). From the header of each commitment (`Encoding.split`) it reads the hash of the working copy's root and the working copy's out-of-domain sample. It checks both working-copy strings (`checkCopy`), the batch string (`HolographicProtocol.checkBatchString`) and the slot (`HolographicProtocol.checkSlot`). -/
def HolographicProtocol.verifyRequest (P : HolographicProtocol)
    (p : P.BatchLayout) (key : IndexKey) (cm cm' : Commitment × Bytes)
    (r : ProofRequest) (proof : RequestProof) :
    DeterministicAlgorithm Bool :=
  let checkCopyOf (cm : Commitment × Bytes) (copy : Bytes) :=
    let (digest, head) := cm
    checkCopy digest head ((head.drop 34).take 32) (head.drop 66) copy
  decides (α := Unit) do
    let (statement, copy, sample) ← checkCopyOf cm proof.copy
    let (statement', copy', sample') ← checkCopyOf cm' proof.copy'
    let (slotsRoot, second, result, _) ← P.checkBatchString p key
      (← P.drawString) statement copy sample
      statement' copy' sample' proof.batch
    P.checkSlot p slotsRoot second result r proof.slotString proof.opening

/-! **Honest provers with joined random tapes.** These are honest provers (`HonestProvers`) with a way to join two random tapes. -/
abbrev JoiningProvers (P : HolographicProtocol) : Type 1 :=
  Σ H : HonestProvers P, H.Tape → H.Tape → H.Tape
abbrev JoiningProvers.provers {P} : JoiningProvers P → HonestProvers P :=
  fun ⟨H, _⟩ => H
abbrev JoiningProvers.join {P} : (x : JoiningProvers P) →
    x.provers.Tape → x.provers.Tape → x.provers.Tape :=
  fun ⟨_, join⟩ => join

/-! **Keyed IOPs.** A _keyed IOP_ is an IOP with its keys, tensors and honest provers. For a type of _prover files_, which select honest provers, it consists of the following.

An IOP (`HolographicProtocol`), a map that reads a batch layout off the number of a length variant and, possibly, bytes, and the _published keys_: for each batch layout an index key and a commit key for each secret (`IndexKey`).
Two maps, which read tensors off its secrets (`Tensors`).
For a prover file and a set of secrets, a set of honest provers with joined random tapes (`JoiningProvers`), which _belong to_ the prover file and are meant for these secrets. -/
structure KeyedIOP (Prover : Type) where
  iop : HolographicProtocol
  batchLayout : (variant : ℕ) → Option Bytes → Option iop.BatchLayout
  key : iop.BatchLayout → IndexKey
  commitKey : iop.BatchLayout → (ofSafeguard : Bool) → IndexKey
  weights : iop.Weights → Tensors
  safeguard : iop.Safeguard → Tensors
  provers : Prover → Set iop.Secrets → Set (JoiningProvers iop)

/-! **Commitments to values of a map on secrets.** A commitment scheme for secrets and a map on secrets, such as one to models, give a commitment scheme for the values of the map. An opening to such a value also names a secret, which the map has to send to this value. -/
def CommitmentScheme.onTensors {Secret Key Commitment Proof Read}
    (S : CommitmentScheme Secret Key Commitment Proof)
    (tensors : Secret → Read) :
    CommitmentScheme Read Key Commitment Proof where
  Opening := Secret × S.Opening
  opens := fun key cm W (w, opening) => do
    pure (tensors w = W && (← S.opens key cm w opening))
  verify := S.verify

/-! **The keys of a compiled IOP.** The _keys_ of a compiled IOP are the two commit keys, and a prover key and a verifier key for each batch layout. The prover key consists of the batch layout and the committed index (`CommittedIndex`). The verifier key consists of the batch layout and the index key. -/
abbrev HolographicProtocol.Keys (P : HolographicProtocol) : Type :=
  ForBoth IndexKey × (P.BatchLayout →
    (P.BatchLayout × CommittedIndex) × P.BatchLayout × IndexKey)
abbrev HolographicProtocol.Keys.commitKeys {P} : Keys P → ForBoth IndexKey :=
  fun (commitKeys, _) => commitKeys
abbrev HolographicProtocol.Keys.index {P} :
    Keys P → P.BatchLayout → CommittedIndex :=
  fun (_, keys) p => let ((_, index), _) := keys p; index
abbrev HolographicProtocol.Keys.indexKey {P} :
    Keys P → P.BatchLayout → IndexKey :=
  fun (_, keys) p => let (_, _, key) := keys p; key

/-! **The indexer of an IOP.** The _indexer_ runs key generation (`HolographicProtocol.makeKeys`) and never refuses. -/
def HolographicProtocol.generateKeys (P : HolographicProtocol) :
    DeterministicAlgorithm (Option P.Keys) := do
  let (commitKeys, made) ← P.makeKeys
  pure (some (commitKeys, fun p => ((p, made p), p, (made p).key)))

end Statements
