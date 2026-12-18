-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestGame.lean: requests that hold their revealed bits, a verifier for them, and the games of soundness. The parties are provider and verifier; this form follows a proposal by the authors named in CREDITS.md, "Further work". Definitions. -/
import KL.CardsListed
import Face.RoundCalls
noncomputable section
namespace KL.OnRequest
open FlashProve VerifiableInference MeasureTheory
open scoped ENNReal

/-- The prompt's words are the score, eight for the seed, the temperature and the tokens. The bits are the values that the safeguards reveal. -/
structure Request where
  (prompt reply : List Token)
  bits : ℕ
/-- Its inputs are the weights' commitment, what is announced beside it (by default the safeguard's), a request and a proof. The key shows in each proof. -/
structure Verifier (Announced : Type := Commitment) where
  (Key Proof : Type)
  key : Proof → Key
  verify : Commitment × Announced → Request → Proof → DeterministicOracleAlgorithm Bool

namespace Verifier
variable {Announced Weights Safeguard : Type} (V : Verifier Announced)
def underRule (rule : HashRule) : Verifier Announced := { V with verify told request proof := (V.verify told request proof).underRule rule }
/-- One verifier for each name, each with a second commitment of its own. -/
@[reducible] def among {Name : Type} (V : Name → Verifier) : Verifier (Name → Commitment) :=
  ⟨Σ name, (V name).Key, Σ name, (V name).Proof, fun proof => ⟨proof.1, (V _).key proof.2⟩, fun told request proof => (V _).verify (told.1, told.2 proof.1) request proof.2⟩
/-- The provider brings the public files with each proof. They must pass a test, and they name the pair of told commitments under which they are checked. -/
@[reducible] def bringing {Files : Type} (V : Files → Verifier) (test : Files → DeterministicOracleAlgorithm Bool) (under : Commitment × Announced → Files → Commitment × Commitment) : Verifier Announced :=
  ⟨Σ files, (V files).Key, Σ files, (V files).Proof, fun proof => ⟨proof.1, (V _).key proof.2⟩, fun told request proof => do pure ((← test proof.1) && (← (V _).verify (under told proof.1) request proof.2))⟩
variable (extractor : Commitment → QueryLog → Option Weights) (extractor' : Announced → QueryLog → Option Safeguard) (Holds : V.Key → Weights → Safeguard → Request → Prop)

/-- **Soundness.** The provider tells its commitments, and then brings a request with a proof. After a yes the request is right for the secrets that are read from the queries up to the telling, but for the error. -/
def Sound (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm ((Commitment × Announced) × State)), committer.QueryBound committerQueries →
    ∀ prover : State → RandomizedOracleAlgorithm (Request × V.Proof), (∀ state, (prover state).QueryBound proverQueries) →
      Prob (do
          let ((told, state), queryLog) ← committer.withQueryLog
          let (request, proof) ← prover state
          let accepted ← (V.verify told request proof).asExperimentStep
          pure (accepted = true ∧ ¬∃ weights ∈ extractor told.1 queryLog, ∃ safeguard ∈ extractor' told.2 queryLog, Holds (V.key proof) weights safeguard request))
        {won | won} ≤ ε (committerQueries + proverQueries)

/-! ## Many proofs. The provider sees each decision before its next step. -/

variable (variants : List Token → List (List Token))
abbrev Provider : Type := AdaptiveParty (Request × V.Proof) (List (List Token × Bool))
abbrev Log : Type := List ((Request × V.Proof) × List (List Token × Bool))
/-- The verifier's decision at each variant of the prompt, such as each score. -/
def answer (told : Commitment × Announced) (sent : Request × V.Proof) : DeterministicOracleAlgorithm (List (List Token × Bool)) :=
  checkEach (fun prompt => V.verify told { sent.1 with prompt } sent.2) (variants sent.1.prompt)
variable {V} in
/-- The verifier has accepted this request under this key. -/
def Log.Accepts (log : V.Log) (key : V.Key) (request : Request) : Prop :=
  ∃ prompt proof each, (({ request with prompt }, proof), each) ∈ log ∧ (request.prompt, true) ∈ each ∧ V.key proof = key
/-- But for the error, what was told, the queries up to the telling and the accepted requests are good together. The verifier's queries aren't counted, and the provider doesn't see them. -/
def Always (Good : Commitment × Announced → QueryLog → (accepted : V.Key → Request → Prop) → Prop) (ε : (queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries proofs : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm ((Commitment × Announced) × State)), committer.QueryBound committerQueries →
    ∀ provider : State → V.Provider, (∀ state, (provider state).Bound proverQueries proofs) →
      Prob (do
          let ((told, state), queryLog) ← committer.withQueryLog
          let log : V.Log ← (provider state).interact (V.answer variants told)
          pure (¬Good told queryLog log.Accepts)) {won | won} ≤ ε (committerQueries + proverQueries) proofs
variable {V} in
/-- Each accepted request holds for these secrets. -/
def AllHold (found : Option Weights) (found' : Option Safeguard) (accepted : V.Key → Request → Prop) : Prop :=
  ∀ key request, accepted key request → ∃ weights ∈ found, ∃ safeguard ∈ found', Holds key weights safeguard request
/-- **Soundness for many proofs.** The secrets are extracted once. -/
def SoundForMany (ε : (queries proofs : ℕ) → ℝ≥0∞) : Prop := V.Always variants (fun told queryLog => AllHold Holds (extractor told.1 queryLog) (extractor' told.2 queryLog)) ε
/-- The same with a second budget, on the queries at counted inputs. -/
def SoundCounting (counted : BitString → Prop) (ε : (countedQueries allQueries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (committerQueries committerCounted proverQueries proverCounted proofs : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm ((Commitment × Announced) × State)),
    committer.QueryBound committerQueries → committer.CountBound counted committerCounted →
    ∀ provider : State → V.Provider, (∀ state, (provider state).Bound proverQueries proofs) → (∀ state, (provider state).CountBound counted proverCounted) →
      Prob (do
          let ((told, state), queryLog) ← committer.withQueryLog
          let log : V.Log ← (provider state).interact (V.answer variants told)
          pure (¬AllHold Holds (extractor told.1 queryLog) (extractor' told.2 queryLog) log.Accepts)) {won | won} ≤ ε (committerCounted + proverCounted) (committerQueries + proverQueries) proofs
end Verifier

/-- The same, where verifier, extractors, relation and provider are picked knowing the public strings, at no cost. The extractors read the other queries. -/
def SoundWhenPicked {Weights Safeguard : Published → Type} (V : Published → Verifier) (extractor : ∀ known, Commitment → QueryLog → Option (Weights known)) (extractor' : ∀ known, Commitment → QueryLog → Option (Safeguard known))
    (Holds : ∀ known, (V known).Key → Weights known → Safeguard known → Request → Prop) (variants : List Token → List (List Token)) (ε : (queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries proofs : ℕ) (State : Published → Type) (committer : ∀ known, RandomizedOracleAlgorithm ((Commitment × Commitment) × State known)), (∀ known, (committer known).QueryBound committerQueries) →
    ∀ provider : ∀ known, State known → (V known).Provider, (∀ known state, (provider known state).Bound proverQueries proofs) →
      ∫⁻ hash, (let known := shown hash; eventProbability (RandomizedOracleAlgorithm.run hash do
          let ((told, state), queryLog) ← (committer known).withQueryLog
          let log : (V known).Log ← (provider known state).interact ((V known).answer variants told)
          let other := withoutValues known queryLog
          pure (¬Verifier.AllHold (Holds known) (extractor known told.1 other) (extractor' known told.2 other) log.Accepts)) {won | won}) ∂uniformRandomOracle ≤ ε (committerQueries + proverQueries) proofs
end KL.OnRequest
