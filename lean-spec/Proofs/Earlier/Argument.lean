-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part.
import Statements.Argument
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **An argument system: the model, the honest committer, the honest prover, the verifier.** An _argument system_ consists of the following.

There are four sets: the _weights_ of a model, the _public parameters_, which are the part of the weights that proofs may reveal, the committer's randomness, and the proofs.
The _model_ maps weights and a list of tokens to the next token, or to nothing. It neither queries the hash function nor samples randomness.
The _honest committer_ samples its randomness (`RandomizedAlgorithm`) and computes the commitment to the weights under it.
The _honest prover_ makes proofs.
The _verifier_ decides. It is deterministic (`DeterministicAlgorithm`). -/
structure ArgumentSystem where
  Weights : Type
  PublicParameters : Type
  publicParameters : Weights → PublicParameters
  CommitmentRandomness : Type
  Proof : Type
  nextToken : Weights → List Token → Option Token
  sampleCommitmentRandomness :
    RandomizedAlgorithm CommitmentRandomness
  commit : Weights → CommitmentRandomness →
    DeterministicAlgorithm Commitment
  prove : Weights → CommitmentRandomness → List Token → List Token →
    RandomizedAlgorithm Proof
  verify : Commitment → List Token → List Token → Proof →
    DeterministicAlgorithm Bool

/-! **The output tokens are the model's.** Output tokens are _the model's_ if each of them is the model's next token after the prompt and the output tokens before it. -/
def ArgumentSystem.IsModelOutput (system : ArgumentSystem)
    (weights : system.Weights) (prompt output : List Token) : Prop :=
  ∀ position (h : position < output.length),
    system.nextToken weights (prompt ++ output.take position) =
      some output[position]

/-! **Soundness: accepted output tokens are those of the model with the extracted weights.** An argument system (`ArgumentSystem`) is _sound_ with error $\varepsilon$ if there is one _extractor_, which maps a commitment and a query log to weights or nothing, with the following property.
Let a cheating committer make at most $n$ hash queries and return a commitment and a state. Let a cheating prover be given the state, make at most $n'$ hash queries, and return a prompt, output tokens and a proof.
The hash function is sampled uniformly at random (`Prob`). The committer runs, then the prover, and then the verifier decides. The extractor is given the commitment and the committer's queries with their answers.
With probability at most $\varepsilon(n + n')$, the verifier accepts, and the extractor gives no weights for which the output tokens are the model's. -/
def Sound (system : ArgumentSystem) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∃ extractor : Commitment → Trace → Option system.Weights,
  ∀ (committerQueries proverQueries : ℕ) (State : Type)
    (committer : RandomizedAlgorithm (Commitment × State)),
    committer.QueryBound committerQueries →
  ∀ prover : State → RandomizedAlgorithm
      (List Token × List Token × system.Proof),
    (∀ state, (prover state).QueryBound proverQueries) →
    Prob (do
        let ((commitment, state), trace) ← committer.withTrace
        let (prompt, output, proof) ← prover state
        let accepted ←
          (system.verify commitment prompt output proof).toRandomized
        pure (extractor commitment trace, prompt, output, accepted))
      {(extracted, prompt, output, accepted) |
        accepted = true ∧
        ¬ ∃ weights, extracted = some weights ∧
          system.IsModelOutput weights prompt output}
      ≤ ε (committerQueries + proverQueries)

/-! **Soundness with a binding commitment.** An argument system (`ArgumentSystem`) is _sound and binding_ with error $\varepsilon$ if there is one extractor with the following two properties, for every committer that makes at most $n$ hash queries and returns a commitment and a state.
The bound of soundness (`Sound`) holds with this extractor.
Let an opener be given the state, make at most $n'$ hash queries, and return weights and commitment randomness. With probability at most $\varepsilon(n + n')$, the honest commitment to these is the committer's commitment, and the extractor doesn't give these weights. -/
def SoundAndBinding (system : ArgumentSystem) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∃ extractor : Commitment → Trace → Option system.Weights,
  ∀ (committerQueries proverQueries : ℕ) (State : Type)
    (committer : RandomizedAlgorithm (Commitment × State)),
    committer.QueryBound committerQueries →
  (∀ prover : State → RandomizedAlgorithm
      (List Token × List Token × system.Proof),
    (∀ state, (prover state).QueryBound proverQueries) →
    Prob (do
        let ((commitment, state), trace) ← committer.withTrace
        let (prompt, output, proof) ← prover state
        let accepted ←
          (system.verify commitment prompt output proof).toRandomized
        pure (extractor commitment trace, prompt, output, accepted))
      {(extracted, prompt, output, accepted) |
        accepted = true ∧
        ¬ ∃ weights, extracted = some weights ∧
          system.IsModelOutput weights prompt output}
      ≤ ε (committerQueries + proverQueries)) ∧
  (∀ opener : State → RandomizedAlgorithm
      (system.Weights × system.CommitmentRandomness),
    (∀ state, (opener state).QueryBound proverQueries) →
    Prob (do
        let ((commitment, state), trace) ← committer.withTrace
        let (weights, randomness) ← opener state
        let recomputed ←
          (system.commit weights randomness).toRandomized
        pure (extractor commitment trace, commitment, weights,
          recomputed))
      {(extracted, commitment, weights, recomputed) |
        recomputed = commitment ∧ extracted ≠ some weights}
      ≤ ε (committerQueries + proverQueries))

/-! **Completeness.** Let it be given which prompts with output tokens are well formed. An argument system (`ArgumentSystem`) is _complete_ with error $\alpha$ if the following holds for all weights, and each well-formed prompt with output tokens that are the model's.
The hash function is sampled uniformly at random (`Prob`). The honest committer commits to the weights, the honest prover computes a proof, and the verifier decides.
It rejects with probability at most $\alpha$. -/
def Complete (system : ArgumentSystem)
    (wellFormed : List Token → List Token → Prop)
    (α : ℝ≥0∞) : Prop :=
  ∀ (weights : system.Weights) (prompt output : List Token),
    wellFormed prompt output →
    system.IsModelOutput weights prompt output →
    Prob (do
        let randomness ← system.sampleCommitmentRandomness
        let commitment ←
          (system.commit weights randomness).toRandomized
        let proof ← system.prove weights randomness prompt output
        (system.verify commitment prompt output proof).toRandomized)
      {accepted | accepted = false}
      ≤ α

/-! **The prover outputs no proof at the specified requests.** An argument system (`ArgumentSystem`) _hands out no proof_ at given requests if every value that its prover can return at them, under any hash function, counts as no proof. -/
def HandsOutNoProof (system : ArgumentSystem)
    (unserved : system.Weights → List Token × List Token → Prop)
    (isNoProof : system.Proof → Prop) : Prop :=
  ∀ (weights : system.Weights)
    (randomness : system.CommitmentRandomness)
    (request : List Token × List Token)
    (hash : Hash) (form : system.Proof),
    unserved weights request →
    (system.prove weights randomness request.1 request.2).run hash
      form ≠ 0 → isNoProof form

/-! **A bound on the hash queries of the honest sampler, committer and prover.** An argument system (`ArgumentSystem`) is _within_ a number if its honest sampler, committer and prover, run once each, make at most this many hash queries in total. -/
def WithinQueryBound (system : ArgumentSystem) (bound : ℕ) : Prop :=
  ∃ sampling committing proving : ℕ,
    sampling + committing + proving ≤ bound ∧
    system.sampleCommitmentRandomness.QueryBound sampling ∧
    (∀ weights randomness, (system.commit weights
      randomness).toRandomized.QueryBound committing) ∧
    (∀ weights randomness prompt output,
      (system.prove weights randomness prompt output).QueryBound
        proving)

/-! **A verifier's view.** A verifier's _view_ holds the commitment, the proofs so far with their prompts and output tokens, its hash queries with their answers, and the numbers that it sampled. -/
structure View (Proof : Type) where
  commitment : Commitment
  proofs : List ((List Token × List Token) × Proof)
  trace : Trace
  randomDraws : List ℕ

/-! **A malicious verifier.** A _malicious verifier_ is as before (`InstanceVerifier`), with a prompt and output tokens as the instance. -/
inductive MaliciousVerifier (Proof : Type) : Type
  | stop : MaliciousVerifier Proof
  | query (input : BitString)
      (next : Digest → MaliciousVerifier Proof) :
      MaliciousVerifier Proof
  | sample (bound : ℕ)
      (next : Fin (bound + 1) → MaliciousVerifier Proof) :
      MaliciousVerifier Proof
  | requestProof (next : List Token × List Token → Proof →
      MaliciousVerifier Proof) : MaliciousVerifier Proof

/-! **A malicious verifier makes at most a given number of queries.** It _makes at most_ $n$ queries if no path of its tree has more. -/
def MaliciousVerifier.QueryBound {Proof : Type} :
    MaliciousVerifier Proof → ℕ → Prop
  | .stop, _ => True
  | .query _ _, 0 => False
  | .query _ next, queries + 1 =>
      ∀ answer, (next answer).QueryBound queries
  | .sample _ next, queries => ∀ draw, (next draw).QueryBound queries
  | .requestProof next, queries =>
      ∀ request proof, (next request proof).QueryBound queries

/-! **The verifier's steps in the real experiment.** The hash function answers the verifier's queries. When the verifier requests a proof, a _chooser_ picks a prompt and output tokens from the view so far, and the honest prover proves them. The steps end when the verifier stops, when it requests a proof and none remains, or when the chooser returns nothing. -/
def realSteps (system : ArgumentSystem)
    (chooser : View system.Proof → Option (List Token × List Token))
    (weights : system.Weights)
    (randomness : system.CommitmentRandomness) :
    MaliciousVerifier system.Proof → ℕ → View system.Proof →
      RandomizedAlgorithm (View system.Proof)
  | .stop, _, view => pure view
  | .query input next, remaining, view =>
    .query input fun answer =>
      realSteps system chooser weights randomness (next answer)
        remaining
        { view with trace := view.trace ++ [(input, answer)] }
  | .sample bound next, remaining, view =>
    .sample bound fun draw =>
      realSteps system chooser weights randomness (next draw) remaining
        { view with randomDraws := view.randomDraws ++ [draw.val] }
  | .requestProof _, 0, view => pure view
  | .requestProof next, remaining + 1, view =>
    match chooser view with
    | none => pure view
    | some request =>
      (system.prove weights randomness request.1 request.2).bind
        fun proof =>
        realSteps system chooser weights randomness
          (next request proof) remaining
          { view with proofs := view.proofs ++ [(request, proof)] }

/-! **The real experiment.** In the _real experiment_, the honest committer commits to the weights, and a malicious verifier (`MaliciousVerifier`) is given the commitment and takes its steps. The result is its view. -/
def realExperiment (system : ArgumentSystem)
    (verifier : Commitment → MaliciousVerifier system.Proof)
    (chooser : View system.Proof → Option (List Token × List Token))
    (weights : system.Weights) (proofCount : ℕ) :
    RandomizedAlgorithm (View system.Proof) := do
  let randomness ← system.sampleCommitmentRandomness
  let commitment ← (system.commit weights randomness).toRandomized
  realSteps system chooser weights randomness (verifier commitment)
    proofCount ⟨commitment, [], [], []⟩

/-! **A simulator.** A _simulator_ keeps a state. It produces a commitment from the public parameters and the largest number of proofs, answers hash queries, and computes each proof from its prompt, its output tokens and a value that it is _told_. -/
structure Simulator (PublicParameters Told Proof : Type) where
  State : Type
  start : PublicParameters → ℕ → PMF (Commitment × State)
  answerQuery : State → BitString → PMF (Digest × State)
  simulateProof : State → List Token × List Token → Told →
    PMF (Proof × State)

/-! **The simulated experiment after the commitment.** The steps are those of the real experiment, with the simulator in place of the hash function and the prover. The told value is a given function of the request. -/
def simulatedSteps {PublicParameters Told Proof : Type}
    (simulator : Simulator PublicParameters Told Proof)
    (told : List Token → List Token → Told)
    (chooser : View Proof → Option (List Token × List Token)) :
    MaliciousVerifier Proof → ℕ → View Proof → simulator.State →
      PMF (View Proof)
  | .stop, _, view, _ => PMF.pure view
  | .query input next, remaining, view, state =>
    (simulator.answerQuery state input).bind fun answered =>
      simulatedSteps simulator told chooser (next answered.1) remaining
        { view with trace := view.trace ++ [(input, answered.1)] }
        answered.2
  | .sample bound next, remaining, view, state =>
    (PMF.uniformOfFintype (Fin (bound + 1))).bind fun draw =>
      simulatedSteps simulator told chooser (next draw) remaining
        { view with randomDraws := view.randomDraws ++ [draw.val] }
        state
  | .requestProof _, 0, view, _ => PMF.pure view
  | .requestProof next, remaining + 1, view, state =>
    match chooser view with
    | none => PMF.pure view
    | some request =>
      (simulator.simulateProof state request
          (told request.1 request.2)).bind fun simulated =>
        simulatedSteps simulator told chooser (next request simulated.1)
          remaining
          { view with proofs := view.proofs ++ [(request, simulated.1)] }
          simulated.2

/-! **The simulated experiment.** In the _simulated experiment_, a simulator produces the commitment, and a malicious verifier (`MaliciousVerifier`) is given it and takes its steps. The result is its view. -/
def simulatedExperiment (system : ArgumentSystem) {Told : Type}
    (simulator : Simulator system.PublicParameters Told system.Proof)
    (told : system.Weights → List Token → List Token → Told)
    (verifier : Commitment → MaliciousVerifier system.Proof)
    (chooser : View system.Proof → Option (List Token × List Token))
    (weights : system.Weights) (proofCount : ℕ) :
    PMF (View system.Proof) :=
  (simulator.start (system.publicParameters weights) proofCount).bind
    fun started =>
    simulatedSteps simulator (told weights) chooser (verifier started.1)
      proofCount ⟨started.1, [], [], []⟩ started.2

/-! **Zero knowledge.** Let a simulator (`Simulator`) be given, and a function of weights and requests, whose value it is told. An argument system (`ArgumentSystem`) is _zero knowledge_ by this simulator, for $K$ proofs and with error $\zeta$, if the following holds.
Let any weights and any chooser of requests be given. Let a malicious verifier make at most $n$ hash queries and be given at most $k \le K$ proofs.
The statistical distance (`statisticalDistance`) between its views in the real experiment (`realExperiment`) and in the simulated one (`simulatedExperiment`) is at most $\zeta(n, k)$, and the simulator never gives two different answers to the same query. -/
def ZeroKnowledge (system : ArgumentSystem) {Told : Type}
    (simulator : Simulator system.PublicParameters Told system.Proof)
    (told : system.Weights → List Token → List Token → Told)
    (replies : ℕ) (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (weights : system.Weights)
    (chooser : View system.Proof → Option (List Token × List Token))
    (verifier : Commitment → MaliciousVerifier system.Proof)
    (queries proofCount : ℕ),
    (∀ commitment, (verifier commitment).QueryBound queries) →
    proofCount ≤ replies →
    let simulated := (simulatedExperiment system simulator told
      verifier chooser weights proofCount).toOuterMeasure
    statisticalDistance
        (Prob (realExperiment system verifier chooser weights
          proofCount))
        simulated ≤ ζ queries proofCount ∧
      simulated {view | ¬ view.trace.Consistent} = 0

end Statements
