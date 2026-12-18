-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
VerifiableInference/Statements.lean

The statements for an argument system for the output tokens of a committed model: soundness,
completeness, zero-knowledge.

`Sound`, `SoundAndBinding`, `SoundOpened`, `Complete`, `ZeroKnowledge` and
`CompleteSoundZeroKnowledge` below are properties that an argument system may have. They are general
definitions that refer to no particular system, and this file proves them for none.
The file imports VerifiableInference/RandomOracleModel.lean and nothing else.
-/
import VerifiableInference.RandomOracleModel
noncomputable section -- Lean itself marks the definitions that it cannot compile

set_option autoImplicit false

open scoped ENNReal

namespace VerifiableInference

/-! ## 1. An argument system: one model, one committer, one prover, one verifier -/

/-- A token. -/
abbrev Token : Type := ℕ

/-- A commitment to the weights of a model, which is a 256-bit digest. The committer publishes
it. -/
abbrev Commitment : Type := Digest

/-- An argument system for the output tokens of a committed model. It consists of the model, the
honest committer, the honest prover and the verifier. The statements of soundness, completeness and
zero knowledge are about these components. -/
structure ArgumentSystem where
  /-- The type of the weights of one model. A commitment commits to such weights. -/
  Weights : Type
  /-- The type of the information about the weights that proofs may reveal. More precisely, it is
  the type of the value that `simulatedExperiment` passes to `Simulator.start`, which computes the
  commitment from this value. -/
  PublicParameters : Type
  /-- The part of the weights that proofs may reveal. -/
  publicParameters : Weights → PublicParameters
  /-- The committer's randomness. -/
  CommitmentRandomness : Type
  /-- A proof. -/
  Proof : Type
  /-- The model. It returns the next token after the given tokens, or `none` if the model has no
  value on them. -/
  nextToken : Weights → List Token → Option Token
  /-- The first step of the honest committer, which samples its randomness. -/
  sampleCommitmentRandomness : RandomizedOracleAlgorithm CommitmentRandomness
  /-- The second step of the honest committer, which computes the commitment to the weights under
  that randomness. -/
  commit : Weights → CommitmentRandomness → DeterministicOracleAlgorithm Commitment
  /-- How an honest proof is made for a prompt and output tokens; it also takes the weights and the
  committer's randomness. -/
  prove : Weights → CommitmentRandomness → List Token → List Token → RandomizedOracleAlgorithm Proof
  /-- Whether a proof passes for a prompt and output tokens under a
  commitment. -/
  verify : Commitment → List Token → List Token → Proof → DeterministicOracleAlgorithm Bool

/-- The decision of the verifier, evaluated with the hash function `hash`. -/
def ArgumentSystem.accepts (system : ArgumentSystem) (hash : Hash) (commitment : Commitment)
    (prompt output : List Token)
    (proof : system.Proof) : Bool :=
  (system.verify commitment prompt output proof).evaluate hash

/-- The output tokens are the output of the model, that is, each output token is the model's next
token after the prompt and the output tokens before it. -/
def ArgumentSystem.IsModelOutput (system : ArgumentSystem) (weights : system.Weights)
    (prompt output : List Token) : Prop :=
  ∀ position (h : position < output.length),
    system.nextToken weights (prompt ++ output.take position) = some output[position]

/-! ## 2. Soundness -/

/-- Soundness. There is one extractor with the following property. Let the committer make at most
`committerQueries` queries to the hash function, and let the prover make at most `proverQueries`
queries. The extractor takes the commitment and the query log of the committer. The probability that
the verifier accepts output tokens that are not the output of the model with the extracted weights
is at most `ε (committerQueries + proverQueries)`.
The prover chooses the prompt and the output tokens. If the extractor returns no weights, every
accepted proof counts as a failure. The committer passes its state to the prover, so the two may act
as one adversary. -/
def Sound (system : ArgumentSystem) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∃ extractor : Commitment → QueryLog → Option system.Weights,
    ∀ (committerQueries proverQueries : ℕ) (State : Type)
      (committer : RandomizedOracleAlgorithm (Commitment × State)),
      committer.QueryBound committerQueries →
      ∀ prover : State → RandomizedOracleAlgorithm (List Token × List Token × system.Proof),
        (∀ state, (prover state).QueryBound proverQueries) →
        Prob (do
            let ((commitment, state), queryLog) ← committer.withQueryLog
            let (prompt, output, proof) ← prover state
            let accepted ← (system.verify commitment prompt output proof).asExperimentStep
            pure (extractor commitment queryLog, prompt, output, accepted))
          {(extracted, prompt, output, accepted) |
            accepted = true ∧
            ¬ ∃ weights, extracted = some weights ∧ system.IsModelOutput weights prompt output}
          ≤ ε (committerQueries + proverQueries)

/-- Soundness with the commitment bound to the weights. There is one extractor such that, for every
committer with at most `committerQueries` queries to the hash function, the following two conditions
hold.
(1) As in `Sound`, for every prover with at most `proverQueries` queries, the probability that the
    verifier accepts output tokens that are not the output of the model with the extracted weights
    is at most `ε (committerQueries + proverQueries)`.
(2) For every opener with at most `proverQueries` queries, the probability of the following event is
    at most `ε (committerQueries + proverQueries)`. The opener returns weights and randomness whose
    commitment is the committer's commitment, and the extractor does not return these weights. -/
def SoundAndBinding (system : ArgumentSystem) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∃ extractor : Commitment → QueryLog → Option system.Weights,
    ∀ (committerQueries proverQueries : ℕ) (State : Type)
      (committer : RandomizedOracleAlgorithm (Commitment × State)),
      committer.QueryBound committerQueries →
      (∀ prover : State → RandomizedOracleAlgorithm (List Token × List Token × system.Proof),
        (∀ state, (prover state).QueryBound proverQueries) →
        Prob (do
            let ((commitment, state), queryLog) ← committer.withQueryLog
            let (prompt, output, proof) ← prover state
            let accepted ← (system.verify commitment prompt output proof).asExperimentStep
            pure (extractor commitment queryLog, prompt, output, accepted))
          {(extracted, prompt, output, accepted) |
            accepted = true ∧
            ¬ ∃ weights, extracted = some weights ∧ system.IsModelOutput weights prompt output}
          ≤ ε (committerQueries + proverQueries)) ∧
      (∀ opener : State → RandomizedOracleAlgorithm (system.Weights × system.CommitmentRandomness),
        (∀ state, (opener state).QueryBound proverQueries) →
        Prob (do
            let ((commitment, state), queryLog) ← committer.withQueryLog
            let (weights, randomness) ← opener state
            let recomputed ← (system.commit weights randomness).asExperimentStep
            pure (extractor commitment queryLog, commitment, weights, recomputed))
          {(extracted, commitment, weights, recomputed) |
            recomputed = commitment ∧ extracted ≠ some weights}
          ≤ ε (committerQueries + proverQueries))

/-- Soundness for an opened commitment. An adversary with at most `queries` queries to the hash
function returns a commitment, weights with randomness, a prompt, output tokens and a proof. The
probability that the commitment to these weights under this randomness is the returned one, the
verifier accepts, and the output tokens are not the model's is at most `ε queries`.

This property follows from `SoundAndBinding` with `2 * ε` in place of `ε`. The proof is not among
these files. It is in the public FlashProve 0.16.0 (`soundOpened_of_soundAndBinding`‡,
lean/VerifiableInference/Checks.lean). -/
def SoundOpened (system : ArgumentSystem) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (queries : ℕ)
    (adversary : RandomizedOracleAlgorithm
      (Commitment × (system.Weights × system.CommitmentRandomness) ×
          (List Token × List Token × system.Proof))),
    adversary.QueryBound queries →
      Prob (do
          let (commitment, (weights, randomness), (prompt, output, proof)) ← adversary
          let recomputed ← (system.commit weights randomness).asExperimentStep
          let accepted ← (system.verify commitment prompt output proof).asExperimentStep
          pure (commitment, recomputed, weights, prompt, output, accepted))
        {(commitment, recomputed, weights, prompt, output, accepted) |
          recomputed = commitment ∧ accepted = true ∧ ¬ system.IsModelOutput weights prompt output}
        ≤ ε queries

/-! ## 3. Completeness -/

/-- Completeness. For all weights, every prompt and every list of output tokens that is the model's
output on that prompt (including the empty list), the proof of the honest committer and prover is
rejected with probability at most α.

A verifier that rejects a request whose output is the model's output, whatever the proof, does not
satisfy this property for any α < 1. The proof is not among these files. It is in the public
FlashProve 0.16.0 (`not_complete_of_rejected`‡, lean/VerifiableInference/NotComplete.lean). The
restriction to a given set of requests is `CompleteOn`
(VerifiableInference/CompletenessOnStatedSet.lean). -/
def Complete (system : ArgumentSystem) (α : ℝ≥0∞) : Prop :=
  ∀ (weights : system.Weights) (prompt output : List Token),
    system.IsModelOutput weights prompt output →
      Prob (do
          let randomness ← system.sampleCommitmentRandomness
          let commitment ← (system.commit weights randomness).asExperimentStep
          let proof ← system.prove weights randomness prompt output
          (system.verify commitment prompt output proof).asExperimentStep)
        {accepted | accepted = false}
        ≤ α

/-! ## 4. Zero-knowledge: the two experiments -/

/-- The view of a verifier. It has four components:
* the commitment;
* the proofs that the verifier obtained, each with its prompt and output tokens;
* the verifier's queries to the hash function, with their answers;
* the verifier's own random choices. -/
structure View (Proof : Type) where
  commitment : Commitment
  proofs : List ((List Token × List Token) × Proof)
  queryLog : QueryLog
  randomSamples : List ℕ

/-- A malicious verifier is an arbitrary strategy of a party that is given the commitment and then
proofs. It is a tree. At each step it
* stops, or
* queries the hash function at a bit string and continues with the answer, or
* samples a number uniformly from 0, …, `bound` and continues with it, or
* requests the next proof and continues with the prompt, the output tokens and the proof that it is
  given. -/
inductive MaliciousVerifier (Proof : Type) : Type
  | stop : MaliciousVerifier Proof
  | query (input : BitString) (next : Digest → MaliciousVerifier Proof) : MaliciousVerifier Proof
  | sample (bound : ℕ) (next : Fin (bound + 1) → MaliciousVerifier Proof) : MaliciousVerifier Proof
  | requestProof (next : List Token × List Token → Proof → MaliciousVerifier Proof) :
      MaliciousVerifier Proof

/-- No branch has more than `queries` hash calls, summed over all of the verifier's turns. -/
def MaliciousVerifier.QueryBound {Proof : Type} : MaliciousVerifier Proof → ℕ → Prop
  | .stop, _ => True
  | .query _ _, 0 => False
  | .query _ next, queries + 1 => ∀ answer, (next answer).QueryBound queries
  | .sample _ next, queries => ∀ draw, (next draw).QueryBound queries
  | .requestProof next, queries => ∀ request proof, (next request proof).QueryBound queries

/-- The steps of the real experiment after the commitment. The number `remaining` is the number of
proofs that the verifier may still request. A request beyond this number ends the experiment.
For each request, `chooser` returns a prompt and output tokens, computed from the verifier's view so
far, or it returns nothing, which ends the experiment. The honest prover then computes the proof. -/
def realSteps (system : ArgumentSystem) (chooser : View system.Proof → Option
    (List Token × List Token))
    (weights : system.Weights) (randomness : system.CommitmentRandomness) :
    MaliciousVerifier system.Proof → ℕ → View system.Proof → RandomizedOracleAlgorithm (View system.Proof)
  | .stop, _, view => pure view
  | .query input next, remaining, view =>
      .query input fun answer =>
        realSteps system chooser weights randomness (next answer) remaining
          { view with queryLog := view.queryLog ++ [(input, answer)] }
  | .sample bound next, remaining, view =>
      .sample bound fun draw =>
        realSteps system chooser weights randomness (next draw) remaining
          { view with randomSamples := view.randomSamples ++ [draw.val] }
  | .requestProof _, 0, view => pure view
  | .requestProof next, remaining + 1, view =>
      match chooser view with
      | none => pure view
      | some request =>
        (system.prove weights randomness request.1 request.2).bind fun proof =>
          realSteps system chooser weights randomness (next request proof) remaining
            { view with proofs := view.proofs ++ [(request, proof)] }

/-- The real experiment: the honest committer commits to the weights; the verifier is given the
commitment and up to `proofCount` proofs of the honest prover. The result is the verifier's view. -/
def realExperiment (system : ArgumentSystem) (verifier : Commitment → MaliciousVerifier
    system.Proof)
    (chooser : View system.Proof → Option (List Token × List Token))
    (weights : system.Weights) (proofCount : ℕ) : RandomizedOracleAlgorithm (View system.Proof) := do
  let randomness ← system.sampleCommitmentRandomness
  let commitment ← (system.commit weights randomness).asExperimentStep
  realSteps system chooser weights randomness (verifier commitment) proofCount
      ⟨commitment, [], [], []⟩

/-- A simulator. It produces a commitment from the public parameters and an upper bound on the
number of proofs. It answers the verifier's queries to the hash function. It produces each proof
from the prompt and the output tokens.
It receives no other input. Beyond these it is given neither the weights nor the committer's
randomness. -/
structure Simulator (PublicParameters Proof : Type) where
  State : Type
  start : PublicParameters → ℕ → PMF (Commitment × State)
  answerQuery : State → BitString → PMF (Digest × State)
  simulateProof : State → List Token × List Token → PMF (Proof × State)

/-- The simulated experiment after the commitment. It has the steps of `realSteps`, with the
simulator replacing the hash function and the prover. -/
def simulatedSteps {PublicParameters Proof : Type}
    (simulator : Simulator PublicParameters Proof)
    (chooser : View Proof → Option (List Token × List Token)) :
    MaliciousVerifier Proof → ℕ → View Proof → simulator.State → PMF (View Proof)
  | .stop, _, view, _ => PMF.pure view
  | .query input next, remaining, view, state =>
      (simulator.answerQuery state input).bind fun answered =>
        simulatedSteps simulator chooser (next answered.1) remaining
          { view with queryLog := view.queryLog ++ [(input, answered.1)] } answered.2
  | .sample bound next, remaining, view, state =>
      (PMF.uniformOfFintype (Fin (bound + 1))).bind fun draw =>
        simulatedSteps simulator chooser (next draw) remaining
          { view with randomSamples := view.randomSamples ++ [draw.val] } state
  | .requestProof _, 0, view, _ => PMF.pure view
  | .requestProof next, remaining + 1, view, state =>
      match chooser view with
      | none => PMF.pure view
      | some request =>
        (simulator.simulateProof state request).bind fun simulated =>
          simulatedSteps simulator chooser (next request simulated.1) remaining
            { view with proofs := view.proofs ++ [(request, simulated.1)] } simulated.2

/-- The simulated experiment: the simulator is given the public parameters of the weights and the
bound `proofCount` on the number of proofs. The experiment then runs `simulatedSteps`, in which the
simulator replaces the hash function and the prover. The result is the verifier's view. -/
def simulatedExperiment (system : ArgumentSystem)
    (simulator : Simulator system.PublicParameters system.Proof)
    (verifier : Commitment → MaliciousVerifier system.Proof)
    (chooser : View system.Proof → Option (List Token × List Token))
    (weights : system.Weights) (proofCount : ℕ) : PMF (View system.Proof) :=
  (simulator.start (system.publicParameters weights) proofCount).bind fun started =>
    simulatedSteps simulator chooser (verifier started.1) proofCount ⟨started.1, [], [], []⟩
        started.2

/-- No query of the log has two different answers. -/
def QueryLog.Consistent (queryLog : QueryLog) : Prop :=
  ∀ input answer answer', (input, answer) ∈ queryLog → (input, answer') ∈ queryLog → answer =
      answer'

/-! ## 5. Zero-knowledge -/

/-- Zero knowledge. There is one simulator with the following property. It receives the public
parameters of the weights, an upper bound on the number of proofs, each query of the verifier to the
hash function, and the prompt and the output tokens of each proof. It answers the queries in place
of the hash function. Consider any weights, any function `chooser` that maps the verifier's view so
far to the next request (`realSteps`) and selects only requests whose output tokens are the model's
output, and any verifier with at most `queries` queries to the hash function that receives the
commitment and up to `proofCount` proofs. Then the following two clauses hold:
* the statistical distance between the verifier's view with the honest committer and prover and the
  output of the simulated experiment is at most `ζ queries proofCount`;
* the simulator never gives two different answers to one query.

`chooser` may depend on the weights and is the same in both experiments. This is a general
definition. The restriction to a given set of requests is `ZeroKnowledgeOn`
(VerifiableInference/SoundnessBindingAndZeroKnowledgeVariants.lean). -/
def ZeroKnowledge (system : ArgumentSystem) (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∃ simulator : Simulator system.PublicParameters system.Proof,
    ∀ (weights : system.Weights)
      (chooser : View system.Proof → Option (List Token × List Token)),
      (∀ view prompt output, chooser view = some (prompt, output) → system.IsModelOutput weights
          prompt output) →
      ∀ (queries : ℕ) (verifier : Commitment → MaliciousVerifier system.Proof) (proofCount : ℕ),
        (∀ commitment, (verifier commitment).QueryBound queries) →
          statisticalDistance
              (Prob (realExperiment system verifier chooser weights proofCount))
              (eventProbability (simulatedExperiment system simulator verifier chooser weights
                  proofCount))
            ≤ ζ queries proofCount
          ∧ eventProbability (simulatedExperiment system simulator verifier chooser weights
              proofCount)
              {view | ¬ view.queryLog.Consistent} = 0

/-! ## 6. The three together -/

/-- The three statements together, with their bounds, in one line:
`CompleteSoundZeroKnowledge system α ε ζ`. This is a general definition. The form on a stated set of
requests is `CompleteSoundZeroKnowledgeOn`
(VerifiableInference/SoundnessBindingAndZeroKnowledgeVariants.lean).
-/
structure CompleteSoundZeroKnowledge (system : ArgumentSystem) (α : ℝ≥0∞) (ε : ℕ → ℝ≥0∞)
    (ζ : ℕ → ℕ → ℝ≥0∞) : Prop where
  sound : Sound system ε
  complete : Complete system α
  zeroKnowledge : ZeroKnowledge system ζ

end VerifiableInference
