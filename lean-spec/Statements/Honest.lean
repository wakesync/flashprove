-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Argument
import Statements.Compiler
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Sent oracles.** A _sent oracle_ has a name, a symbol at each position, and a hash tree (`OracleFormat.build`). -/
abbrev SentOracle : Type := ℕ × (ℕ → Bytes) × Tree

/-! **The proof string of an IOP execution.** A prover strategy (`Strategy`) is _serialized_ against an interactive verifier $V$ by appending, to given bytes, what $V$ reads when it is executed on the proof string (`Verifier.run`). The moves of $V$ are treated as follows, where $i$ counts the oracles so far.

- _Message_: the strategy's prover message is appended.
- _Oracle_: the hash tree of the strategy's oracle is built with the salts of number $i$, and the root is appended.
- _Toss_: for $d > 0$ bits of work, the first number that passes among those below $2^{d+9}$ (`search`), or $0$ if none does, is appended in $8$ bytes. The coins are then taken from the transcript state.
- _Query_: the opening of the oracle's hash tree is appended.

The result consists of the proof string, the result of $V$, and the success bit of the strategy. There is no result if $V$ rejects or queries an oracle that wasn't sent, or if the strategy's move doesn't match the move of $V$. Lengths aren't checked. -/
def Verifier.write {α : Type} (salts : ℕ × ℕ → Bytes) :
    Verifier α → Strategy → (i : ℕ) → Transcript → List SentOracle →
      (proofString : Bytes) →
      DeterministicAlgorithm (Option (Bytes × α × Bool))
  | .accept result, .done kept, _, _, _, proofString =>
    pure (some (proofString, result, kept))
  | .message _ next, .message bytes rest, i, transcript, sent, proofString =>
    (next bytes).write salts rest i
      { transcript with pending := transcript.pending ++ bytes }
      sent (proofString ++ bytes)
  | .oracle name format next, .oracle symbols rest, i, transcript,
      sent, proofString => do
    let tree ← format.build (salts ⟨i, ·⟩) symbols
    next.write salts rest (i + 1)
      (← transcript.absorb "root" tree.root)
      ((name, symbols, tree) :: sent) (proofString ++ tree.root)
  | .toss work count next, .toss rest, i, transcript, sent, proofString => do
    let flushed ← transcript.flush
    let (ready, written) ← (if work = 0 then pure (flushed, proofString)
      else do
        let n ← search work flushed.state (2 ^ (work + 9))
        let bytes := littleEndian 8 (n.getD 0)
        pure (← flushed.absorb "c" bytes, proofString ++ bytes))
    let coins ← coinsFrom ready.state count
    (next coins).write salts (rest coins) i
      (← ready.absorb "drawn" []) sent written
  | .query name places next, strategy, i, transcript, sent, proofString =>
    match sent.lookup name with
    | none => pure none
    | some (symbols, tree) => do
      (next (places.map symbols)).write salts strategy i
        (← transcript.flush) sent (proofString ++ tree.opening places)
  | _, _, _, _, _, _ => pure none

/-! **Two proof attempts.** The first proof attempt is serialized. If it has no result or its success bit is $0$, the second is serialized instead, whatever its success bit. The output says which proof attempt was used. It has the proof string and the verifier's result of this proof attempt, or the empty string and nothing. -/
def twoAttempts {α : Type} (attempt : (second : Bool) →
      DeterministicAlgorithm (Option (Bytes × α × Bool))) :
    DeterministicAlgorithm (Bool × Bytes × Option α) := do
  if let some (proofString, result, true) ←
      attempt (second := false) then
    pure (false, proofString, some result)
  else
    let last ← attempt (second := true)
    pure (true, last.elim [] Prod.fst, last.map (·.snd.fst))

/-! **A committed index.** A _committed index_ consists of an index key (`IndexKey`) and the oracles under it. It is empty by default. -/
structure CommittedIndex where
  key : IndexKey := {}
  sent : List SentOracle := []

/-! **The commitment to an index.** The indexer builds a hash tree over the codeword of the index, without salts (`OracleFormat.build`). The index commitment consists of the root, the evaluation point for this root and the claimed evaluations at this point. The key identifier is that of the index commitment (`PublicIndex.check`). -/
def PublicIndex.commit (I : PublicIndex) (string : List Bytes) :
    DeterministicAlgorithm CommittedIndex := do
  let noSalt (_ : ℕ) : Bytes := []
  let tree ← I.format.build noSalt (I.word string)
  let point ← I.point tree.root
  let committed := tree.root ++ point ++ I.answer string point
  pure ⟨⟨← I.identifier committed, committed⟩,
    [(indexOracle, I.word string, tree)]⟩

/-! **The index of a commit IOP.** If an encoding has an index, the index is committed to (`PublicIndex.commit`), with the empty string in place of $\Sigma$. Otherwise the committed index is empty. -/
def Encoding.indexer {Secret : Type} (S : Encoding Secret) :
    DeterministicAlgorithm CommittedIndex :=
  S.index.elim (pure {}) (·.commit [])

/-! **Commit outputs.** A _commit output_ of a committed secret consists of the following.

- The commitment, its commit string or link proof, and its working-copy string.
- What the proof of a batch uses: a commitment summary, the out-of-domain sample of the working copy, and the working copy.
- The key of the commit IOP's index. -/
structure CommitOutput where
  commitment : Commitment
  (proof copy statement sample : Bytes)
  sent : (ℕ → Bytes) × Tree
  key : IndexKey := {}

/-! **The commit output of a secret.** The commit output of a secret by an encoding prover (`Committer`) contains the proof strings that the check of a commit or link proof reads (`Encoding.checkString`). It is computed as follows.

1. The index is committed to (`Encoding.indexer`). The hash trees of the codeword and of the working copy are built. The evaluation point is drawn from the codeword's root, and the honest evaluations at it are computed. The root, the evaluation point and the evaluations are put in a salted commitment, from which the commitment is derived.
2. An execution of the commit or link IOP is serialized (`Verifier.write`) after the opening of the salted commitment, in at most two proof attempts (`twoAttempts`). A commit IOP also opens the index.

Two tables of salts are used: one for the codeword and the salted commitment, and one for the working copy and the proof. -/
def Encoding.commitOutput {Secret : Type} (S : Encoding Secret)
    (ofSafeguard linking : Bool) (string : List Bytes)
    (secret : Secret) (committer : Committer S)
    (salts fresh : Salts) : DeterministicAlgorithm CommitOutput := do
  let index ← S.indexer
  let symbols := S.encode string secret committer.randomness
  let word ← S.word.build (salts ⟨0, 0, ·⟩) symbols
  let copy ← S.copy.build (fresh ⟨1, 1, ·⟩) (committer.copy string)
  let point ← S.point ofSafeguard word.root
  let answer :=
    S.honestOutOfDomainAnswer string secret committer.randomness point
  let salt (_ : ℕ) := salts (0, 1, 0)
  let symbol (_ : ℕ) := word.root ++ point ++ answer
  let committed ← S.saltedCommitment.build salt symbol
  let commitment ← S.ofSaltedCommitment committed.root
  let copyHash ← hash (tagged 21 copy.root)
  let head (second : Bool) : Bytes :=
    [if linking then 1 else 0, if second then 1 else 0] ++
      committed.root ++ copyHash
  let indexPoint := index.key.sample.take 32
  let iop second := if linking
    then S.link second string point answer indexPoint
    else S.offline second string point answer index.key.sample
  let marker := if linking then (roleTags ofSafeguard).link
    else (roleTags ofSafeguard).commit
  let attempt (second : Bool) := do
    (iop second).write (fresh ⟨2 + second.toNat, ·⟩)
      (committer.prover second string point indexPoint) 0
      (← chain (littleEndian 32 0) marker
        (S.proofLabel ++ index.key.tagBytes ++ S.label ++ head second))
      ((1, symbols, word) :: if linking then [] else index.sent)
      (committed.opening [0])
  let (second, proofString, result) ← twoAttempts attempt
  let sample := result.getD []
  let copyString := littleEndian 4 1 ++ copy.root
  pure ⟨commitment, head second ++ sample ++ proofString, copyString,
    digestBytes commitment ++
      (← hash (tagged 9 (head second ++ sample))) ++
      (← hash (tagged 9 copyString)),
    sample, (committer.copy string, copy), index.key⟩

/-! **The commit outputs of both secrets.** The honest provers (`HonestProvers`) compute the commit outputs of weights and safeguard with the same two tables of salts, where the groups of salts for the safeguard begin at group $4$. They make link proofs if they have a random tape for a renewal. -/
def HonestProvers.commitOutputs {P : HolographicProtocol}
    (H : HonestProvers P) (secrets : P.Secrets) (ρ : H.Tape)
    (ρ' : Option H.LinkTape) (salts fresh : Salts) :
    DeterministicAlgorithm (ForBoth CommitOutput) := do
  let string ← P.drawString
  let committers := H.committers secrets ρ ρ'
  let later (table : Salts) : Salts :=
    fun (group, index) => table (4 + group, index)
  pure (
    ← P.weights.commitOutput (ofSafeguard := false) ρ'.isSome string
      secrets.weights committers.weights salts fresh,
    ← P.safeguard.commitOutput (ofSafeguard := true) ρ'.isSome string
      secrets.safeguard committers.safeguard (later salts) (later fresh))

/-! **Published proof strings.** The _published proof strings_ of two commit outputs form a proof-string tuple (`ProofStrings`) without a batch string and a client string. After a renewal, the commit strings and their index keys are the earlier ones, and the new proof strings are the link proofs. -/
def publishedStrings (earlier : Option ProofStrings)
    (outputs : ForBoth CommitOutput) : ProofStrings :=
  let proofStrings : Option SecretStrings → CommitOutput → SecretStrings
    | none, new => ⟨new.proof, new.copy, none, new.key⟩
    | some old, new => { old with copy := new.copy, link := some new.proof }
  ⟨proofStrings (earlier.map (·.weights)) outputs.weights,
    proofStrings (earlier.map (·.safeguard)) outputs.safeguard,
    outputs.safeguard.commitment, [], []⟩

/-! **The key generator (indexer) for batch layouts.** The _indexer_, or key generator, commits to each index in the IOP's list, and so to the index of each batch layout. A batch layout without an index gets the empty committed index. -/
def HolographicProtocol.indexer (P : HolographicProtocol) :
    DeterministicAlgorithm (P.BatchLayout → CommittedIndex) := do
  let made ← P.indices.mapM fun I => do I.commit (← P.drawString)
  pure fun p => made.getD (P.indexOf p) {}

/-! **The proof of a batch.** Let $\Pi$ be a protocol (`HolographicProtocol`). Take a batch layout, a committed index (`CommittedIndex`), the commit outputs of both secrets (`HonestProvers.commitOutputs`), and the prompts and outputs of a batch. An online prover (`OnlineProver`) makes the batch string and, for each slot, a client string and the opening of the slot's safeguard bits.

1. Each slot gets three salted commitments, which are salted hashes. The first hashes the client mask, an auxiliary commitment to $20$ zero bytes (`HolographicProtocol.checkSlotString`), the prompt without its score, and the output. The second hashes $32$ zero bytes, and the third the safeguard-bit mask.
2. A hash tree is built over the hashes of the slots' salted commitments.
3. An execution of the online IOP is serialized (`Verifier.write`), after the flag bytes, the root of the slots' tree and $32$ zero bytes. Both working copies and the codeword of the index count as sent oracles.

A client string contains the client mask and the salts of the first salted commitment, and an opening those of the third. Both contain the slot's other two salted commitments and its authentication path. -/
def HolographicProtocol.proveBatch (P : HolographicProtocol)
    (p : P.BatchLayout) (index : CommittedIndex)
    (outputs : ForBoth CommitOutput)
    (messages : List (List Token × List Token)) (online : OnlineProver)
    (salts : Salts) :
    DeterministicAlgorithm (Bytes × (ℕ → Bytes × Bytes)) := do
  let (model, guard) := outputs
  let zeros := littleEndian 32 0
  let point := index.key.sample.take 32
  let requestMask slot := let (mask, _) := online.masks point slot; mask
  let bitsMask slot := let (_, mask) := online.masks point slot; mask
  let salted ← (List.range (P.maxBatchSize p)).mapM fun slot => do
    let (prompt, output) := messages.getD slot ([], [])
    let reply ← hash (tagged 23
      (salts (0, slot, 1) ++ littleEndian 20 0))
    pure (← hash (tagged 6 (salts (0, slot, 0) ++
        requestMask slot ++ reply ++ wordBytes prompt.tail ++
        wordBytes output)),
      ← hash (tagged 26 (salts (1, slot, 1) ++ zeros)),
      ← hash (tagged 24 (salts (1, slot, 0) ++ bitsMask slot)))
  let slots ← Tree.over (← salted.mapM fun (request, empty, bits) =>
    hash (tagged 22 (request ++ empty ++ bits)))
  let string ← P.drawString
  let head (second : Bool) : Bytes :=
    [0, if second then 1 else 0] ++ slots.root ++ zeros
  let (second, proofString, _) ← twoAttempts fun second => do
    (P.onlineBatch p second string model.sample guard.sample
        index.key.sample).write
      (fun index => salts (2 + second.toNat, index))
      (online.prover second string model.sample guard.sample point) 0
      (← chain (littleEndian 32 0) "batch" (P.batchHeader p index.key ++
        model.statement ++ head second ++ guard.statement))
      ([(1, model.sent), (8, guard.sent)] ++ index.sent) []
  pure (head second ++ proofString, fun slot =>
    let (request, empty, bits) := salted.getD slot ([], [], [])
    let path := slots.opening [slot]
    ([0] ++ littleEndian 4 slot ++ empty ++ bits ++
        salts (0, slot, 0) ++ requestMask slot ++
        salts (0, slot, 1) ++ littleEndian 20 0 ++ path,
      littleEndian 4 slot ++ request ++ empty ++
        salts (1, slot, 0) ++ bitsMask slot ++ path))

/-! **Random tables of salts.** A random table of salts (`Salts`) has $8$ groups of $2^{26}$ trees with $2^{35}$ leaves each. The salts of group $0$ have a given length, and all others have $32$ bytes. They are drawn uniformly. Outside these ranges a salt consists of zero bytes. -/
def drawSalts (first : ℕ) : RandomizedAlgorithm Salts :=
  let length : ℕ × ℕ × ℕ → ℕ
    | (group, _) => if group = 0 then first else 32
  let indices := (List.range 8).product
    ((List.range (2 ^ 26)).product (List.range (2 ^ 35)))
  let draw (index : ℕ × ℕ × ℕ) (table : Salts) := do
    let value ← RandomizedAlgorithm.sample (256 ^ length index - 1) .done
    pure (Function.update table index (littleEndian (length index) value))
  let zeros (index : ℕ × ℕ × ℕ) := littleEndian (length index) 0
  indices.foldrM draw zeros

/-! **Steps under the proof-of-work fallback.** A deterministic algorithm is executed under the proof-of-work fallback (`workFallback`), as a step of a randomized one. -/
def withWorkFallback {α : Type} (step : DeterministicAlgorithm α) :
    RandomizedAlgorithm α :=
  (step.underOverride workFallback).toRandomized

/-! **The zero-knowledge error.** The _zero-knowledge error_ at $n$ hash queries by the adversary and $k$ proofs is
$$\zeta(n, k) = \frac{(k + 6)\,(9 n + 3 \cdot 2^{53} (k + 16))}{2^{231}}.$$ -/
def zeroKnowledgeErrorAt (n k : ℕ) : ℝ≥0∞ :=
  (k + 6) * (9 * n + 3 * 2 ^ 53 * (k + 16)) / 2 ^ 231

end Statements
