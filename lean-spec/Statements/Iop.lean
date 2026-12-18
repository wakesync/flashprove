-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.InteractiveProof
import Statements.Service
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Claim interfaces.** A _claim interface_ says what is committed and what is claimed, in the form that the compiler reads.

What is committed are _weights_ $w$ and a _safeguard_ $g$.
The weights map a list of numbers to the next token, or to nothing.
Some prompts with outputs are _well formed_, and some outputs are _valid_ for $w$ and a prompt. Here a prompt begins with its score. The compiler uses neither the valid outputs nor the next token. -/
structure ClaimInterface where
  (Weights Safeguard : Type)
  nextToken : Weights → List Token → Option Token
  WellFormed : (prompt output : List Token) → Prop
  ValidOutput : Weights → (prompt output : List Token) → Prop

/-! **An index.** An _index_ $I$ is public data that a verifier is meant to read at a few positions only. It may depend on the random string $\Sigma$ of the protocol.

It is encoded as an oracle, its _codeword_, which has an oracle format (`OracleFormat`).
At an evaluation point of $32$ bytes, some byte strings are _correct evaluations_, and the indexer writes a given byte string as its claimed evaluations.
A byte string, its _index label_, is hashed with its key (`PublicIndex.check`). -/
structure PublicIndex where
  format : OracleFormat
  word : (string : List Bytes) → (place : ℕ) → Bytes
  IsAnswer : (string : List Bytes) → (point answer : Bytes) → Prop
  answer : (string : List Bytes) → (point : Bytes) → Bytes
  label : Bytes

/-! **An encoder with two IOPs.** An _encoding_ $S$ of secrets consists of the following, which may depend on the random string $\Sigma$ of the protocol.

The encoder maps a secret and randomness to an oracle, the _codeword_. The commitment is to the codeword. Batches open a second encoding, the _working copy_, which can be renewed. Each has an oracle format (`OracleFormat`).
An _out-of-domain sample_ consists of an _evaluation point_, which is a string of $32$ bytes that the verifier draws, and _claimed evaluations_, a byte string of a given length. The honest evaluations depend on the secret, the encoder's randomness and the evaluation point.
The _commit IOP_, also called the offline IOP, is meant to show that the codeword encodes a secret. Its result is an out-of-domain sample that singles out the same secret in the first working copy. The _link IOP_ gives such a sample for a new working copy. Their verifiers (`Verifier`) are given the codeword and its sample, and don't read the working copy. Each IOP has a first and a second proof attempt.
The commit IOP may have an index of its own (`PublicIndex`). Its verifier is then also given the out-of-domain sample of the index and reads its codeword. The verifier of the link IOP is given only the evaluation point of this sample.
Two byte strings, the _commit-key label_ and the _proof label_, are hashed with each execution of these IOPs, and the first also with each commitment. -/
structure Encoding (Secret : Type) where
  (word copy : OracleFormat)
  EncodingRandomness : Type
  encode : (string : List Bytes) → Secret →
    EncodingRandomness → (place : ℕ) → Bytes
  answerLength : ℕ
  honestOutOfDomainAnswer : (string : List Bytes) → Secret →
    EncodingRandomness → (point : Bytes) → Bytes
  (offline link : (second : Bool) → (string : List Bytes) →
    (point answer indexSample : Bytes) → Verifier Bytes)
  index : Option PublicIndex
  (label proofLabel : Bytes)

/-! **IOPs of FlashProve: two encodings, indices and three IOPs.** The _IOP_ $\Pi$ of a protocol is a linkable holographic interactive oracle proof for a claim interface. It doesn't query the hash function. It consists of the following.

The verifier first sends a public _random string_ $\Sigma$, with one entry for each of a list of names.
The weights and the safeguard each have an encoding, with a commit and a link IOP.
Requests are proved in batches, each with a _batch layout_ $p$.

- The batch layout has two byte strings, of which the first is its _batch label_.
- It says how many _slots_ a batch has, which lists of requests (`ClientRequest`) can form a batch, and which prompts are _allowed_ for their score and temperature.
- At $p$, the _safeguard bits_ of $w$ and $g$ on a prompt and an output are given as a natural number that encodes them, and so are those of each slot of a batch. No definition or theorem on this page uses these numbers.
There is a list of indices (`PublicIndex`), and each batch layout gives a position in it.
The _online IOP_ is meant to show that the outputs of a batch are valid for the weights that the working copy encodes. Its verifier (`Verifier`) is given the out-of-domain samples of both working copies and of the index, and ends with a _batch result_. It has a first and a second proof attempt.
The client of a slot accepts or rejects a batch result, given its prompt, its output and a byte string, its _client mask_. With another byte string, the _safeguard-bit mask_, safeguard bits or nothing are read off the slot. The batch layout gives the length of these _slot masks_. -/
structure HolographicProtocol extends ClaimInterface where
  randomString : List Bytes
  weights : Encoding Weights
  safeguard : Encoding Safeguard
  BatchLayout : Type
  maxBatchSize : BatchLayout → ℕ
  describe : BatchLayout → Bytes × Bytes
  Admitted : BatchLayout → List ClientRequest → Prop
  Allows : BatchLayout → (prompt : List Token) → Prop
  bits : BatchLayout → Weights → Safeguard →
    (prompt output : List Token) → ℕ
  bitsAt : BatchLayout → Weights → Safeguard →
    List (List Token × List Token) → (slot : ℕ) → ℕ
  indices : List PublicIndex
  indexOf : BatchLayout → ℕ
  BatchResult : Type
  onlineBatch : BatchLayout → (second : Bool) → (string : List Bytes) →
    (sample sample' indexSample : Bytes) → Verifier BatchResult
  maskLength : BatchLayout → ℕ
  acceptsSlot : BatchLayout → (second : Bool) → BatchResult → (slot : ℕ) →
    (mask : Bytes) → (prompt output : List Token) → Prop
  readBits : BatchLayout → (second : Bool) → BatchResult → (slot : ℕ) →
    (mask : Bytes) → Option ℕ

/-! **The index of a batch layout.** The _index of a batch layout_ is the one at its position in the list. Past the end of the list there is none. -/
def HolographicProtocol.index (P : HolographicProtocol)
    (p : P.BatchLayout) : Option PublicIndex :=
  P.indices[P.indexOf p]?

/-! **Pairs for both secrets.** These are pairs of one entry for the weights and one for the safeguard. -/
abbrev ForBoth (α : Type) (β : Type := α) : Type := α × β
abbrev ForBoth.weights {α β} : ForBoth α β → α
  | (w, _) => w
abbrev ForBoth.safeguard {α β} : ForBoth α β → β
  | (_, g) => g

/-! **Secrets of a provider.** The _secrets_ of a provider are weights $w$ and a safeguard $g$. -/
abbrev HolographicProtocol.Secrets (P : HolographicProtocol) : Type :=
  ForBoth P.Weights P.Safeguard

/-! **Encoding provers: the honest side of one encoding.** An _encoding prover_ for an encoding (`Encoding`) consists of the encoder's randomness, the working copy, and prover strategies (`Strategy`). There is one strategy for each proof attempt at the commit or the link IOP, each evaluation point, and each evaluation point in the out-of-domain sample of the encoding's index. Working copy and prover strategy may depend on $\Sigma$. -/
structure Committer {Secret : Type} (S : Encoding Secret) where
  randomness : S.EncodingRandomness
  copy : (string : List Bytes) → (place : ℕ) → Bytes
  prover : (second : Bool) → (string : List Bytes) →
    (point indexPoint : Bytes) → Strategy

/-! **Online provers: the honest side of a batch.** An _online prover_ consists of a client mask and a safeguard-bit mask for each slot, and a prover strategy for each proof attempt at the online IOP. Slot masks and prover strategy may depend on the evaluation point in the out-of-domain sample of the index, and the strategy also on $\Sigma$ and the out-of-domain samples of both working copies. -/
structure OnlineProver where
  masks : (indexPoint : Bytes) → (slot : ℕ) → Bytes × Bytes
  prover : (second : Bool) → (string : List Bytes) →
    (sample sample' indexPoint : Bytes) → Strategy

/-! **The honest provers of an IOP, with their settings.** The _honest provers_ $H$ of an IOP (`HolographicProtocol`) consist of the following. Informally, a first proof attempt hides the secrets but can fail, and a second always succeeds but needn't hide them.

Three algorithms draw _random tapes_: $\rho$ for the commitments, $\rho'$ for a renewal of the working copies, and $\tau$ for a batch.
The weights and $\rho$ determine an encoding prover for the weights, and both secrets and $\rho$ determine one for the safeguard. These execute the commit IOP. With a random tape $\rho'$ they determine encoding provers with new working copies, which execute the link IOP.
A batch layout, the secrets, the random tapes, and the prompts and outputs of a batch determine an online prover.
There are a number of batches for which the working copies suffice, a batch layout for each request on its own, and for each client request a list of the scores to try. The compiler uses none of these. -/
structure HonestProvers (P : HolographicProtocol) where
  (Tape LinkTape BatchTape : Type)
  sampleTape : RandomizedAlgorithm Tape
  sampleLinkTape : RandomizedAlgorithm LinkTape
  sampleBatchTape : P.BatchLayout → RandomizedAlgorithm BatchTape
  modelCommitter : P.Weights → Tape → Option LinkTape →
    Committer P.weights
  safeguardCommitter : P.Secrets → Tape → Option LinkTape →
    Committer P.safeguard
  onlineProver : P.BatchLayout → P.Secrets → Tape → Option LinkTape →
    BatchTape → List (List Token × List Token) → OnlineProver
  onlineRunsPerCopy : ℕ
  alone : List Token × List Token → P.BatchLayout
  scoresToTry : ClientRequest → List ℕ

/-! **Both encoding provers.** The encoding provers for given secrets and random tapes are the one for the weights and the one for the safeguard. -/
abbrev HonestProvers.committers {P : HolographicProtocol}
    (H : HonestProvers P) (secrets : P.Secrets) (ρ : H.Tape)
    (ρ' : Option H.LinkTape) :
    ForBoth (Committer P.weights) (Committer P.safeguard) :=
  (H.modelCommitter secrets.weights ρ ρ', H.safeguardCommitter secrets ρ ρ')

/-! **IOPs with other domain separators.** An IOP (`HolographicProtocol`) _with other domain separators_ has given byte strings in place of the following.

- The commit-key label and the proof label of each encoding (`Encoding`).
- The first string of each batch layout, its batch label.
- The index label of each index of a batch layout.

The indices of the encodings get other index labels if these are given, and have their own otherwise. -/
abbrev HolographicProtocol.withSeparators (P : HolographicProtocol)
    (label label' proofLabel proofLabel' : Bytes)
    (description : P.BatchLayout → Bytes) (indexLabel : ℕ → Bytes)
    (commitIndexLabels : Option (ForBoth Bytes) := none) :
    HolographicProtocol :=
  let relabelled (I : Option PublicIndex) (new : Option Bytes) :=
    I.map fun I => { I with label := new.getD I.label }
  { P with
    weights := { P.weights with
      label, proofLabel
      index := relabelled P.weights.index
        (commitIndexLabels.map (·.weights)) }
    safeguard := { P.safeguard with
      label := label', proofLabel := proofLabel'
      index := relabelled P.safeguard.index
        (commitIndexLabels.map (·.safeguard)) }
    describe p := let (_, rest) := P.describe p; (description p, rest)
    indices := P.indices.mapIdx fun i I =>
      { I with label := indexLabel i } }

end Statements
