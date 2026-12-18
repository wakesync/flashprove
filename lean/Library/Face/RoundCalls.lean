-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/RoundCalls.lean: games of soundness with TWO budgets: all queries of committer and prover, and those among them at a counted sort of inputs. Definitions.
-/
import Face.AdaptiveEach
import Face.AdaptiveVerdicts

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference

/-- No branch of this tree holds more than n hash calls at counted inputs; other calls are free. Asking the same input again is one more call. -/
def RandomizedOracleAlgorithm.CountBound {α : Type} (counted : BitString → Prop) : RandomizedOracleAlgorithm α → ℕ → Prop
  | .done _, _ => True
  | .query input next, n => ∃ m ≤ n, (counted input → m < n) ∧ ∀ answer, (next answer).CountBound counted m
  | .sample _ next, n => ∀ draw, (next draw).CountBound counted n

/-- The same for a prover that sees decisions. The queries of the checks are not its own. -/
def AdaptiveProverEach.CountBound {Proof : Type} (counted : BitString → Prop) : AdaptiveProverEach Proof → ℕ → Prop
  | .stop, _ => True
  | .query input next, n => ∃ m ≤ n, (counted input → m < n) ∧ ∀ answer, (next answer).CountBound counted m
  | .sample _ next, n => ∀ draw, (next draw).CountBound counted n
  | .send _ _ _ next, n => ∀ decisions, (next decisions).CountBound counted n

/-- The same for a party that sees what its sendings bring. -/
def AdaptiveParty.CountBound {Sent Seen : Type} (counted : BitString → Prop) : AdaptiveParty Sent Seen → ℕ → Prop
  | .stop, _ => True
  | .query input next, n => ∃ m ≤ n, (counted input → m < n) ∧ ∀ answer, (next answer).CountBound counted m
  | .sample _ next, n => ∀ draw, (next draw).CountBound counted n
  | .send _ next, n => ∀ seen, (next seen).CountBound counted n

/-- SoundAdaptiveAtEachWith, game and event word for word, with a second budget: the error reads the counted queries of committer and prover, all their queries, and the number of proofs. -/
def SoundAdaptiveCounting (system : ArgumentSystem) (extractor : Commitment → QueryLog → Option system.Weights)
    (claim : system.Weights → List Token → List Token → Prop) (variants : List Token → List (List Token)) (counted : BitString → Prop)
    (ε : (countedQueries allQueries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (committerQueries committerCounted proverQueries proverCounted proofCount : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm (Commitment × State)),
    committer.QueryBound committerQueries → committer.CountBound counted committerCounted →
    ∀ prover : State → AdaptiveProverEach system.Proof,
      (∀ state, (prover state).Bound proverQueries proofCount) → (∀ state, (prover state).CountBound counted proverCounted) →
      Prob (do
          let ((commitment, state), queryLog) ← committer.withQueryLog
          let checked ← system.interactEach variants commitment (prover state)
          pure (extractor commitment queryLog, checked))
        {(extracted, checked) |
          ∃ prompt output, (prompt, output, true) ∈ checked ∧ ¬ ∃ weights, extracted = some weights ∧ claim weights prompt output}
        ≤ ε (committerCounted + proverCounted) (committerQueries + proverQueries) proofCount

/-- VerdictsSoundAdaptiveAtEach, game and event word for word, with the second budget. -/
def VerdictsSoundAdaptiveCounting {Announced Weights Safeguard : Type} (bitCheck : BitCheck Announced) (variants : List Token → List (List Token))
    (extractor : Commitment → QueryLog → Option Weights) (extractor' : Announced → QueryLog → Option Safeguard)
    (IsRight : Weights → Safeguard → List Token → List Token → bitCheck.Reading → Prop) (counted : BitString → Prop)
    (ε : (countedQueries allQueries answers : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (committerQueries committerCounted providerQueries providerCounted answers : ℕ) (State : Type)
    (committer : RandomizedOracleAlgorithm ((Commitment × Announced) × State)), committer.QueryBound committerQueries → committer.CountBound counted committerCounted →
    ∀ provider : State → AdaptiveParty (List Token × List Token × bitCheck.ClientFiles × bitCheck.Evidence)
        (List (List Token × Bool) × (ℕ → Option bitCheck.Reading)),
      (∀ state, (provider state).Bound providerQueries answers) → (∀ state, (provider state).CountBound counted providerCounted) →
      Prob (do
          let ((commitments, state), queryLog) ← committer.withQueryLog
          let checked ← (provider state).interact (bitCheck.answer variants commitments)
          pure (extractor commitments.1 queryLog, extractor' commitments.2 queryLog, checked))
        {(extracted, extracted', checked) | ∃ prompt output files evidence each readings variant,
          ((prompt, output, files, evidence), each, readings) ∈ checked ∧ (variant, true) ∈ each ∧
          ∃ r ∈ readings (bitCheck.slot files), ¬ ∃ weights ∈ extracted, ∃ safeguard ∈ extracted', IsRight weights safeguard variant output r}
        ≤ ε (committerCounted + providerCounted) (committerQueries + providerQueries) answers

end VerifiableInference

namespace FlashProve
open VerifiableInference

/-- The input is a string of an odd number of bytes whose last byte, less 128 if it is above 127, is one of these numbers. Every input tagged with one of these uses (Compiler.tagged) is such a string. -/
def Compiler.EndsInUse (uses : List ℕ) (input : BitString) : Prop :=
  ∃ bytes : Compiler.Bytes, input = (bytes.flatMap fun byte => (List.range 8).map byte.toNat.testBit) ∧ bytes.length % 2 = 1 ∧ (bytes.getLastD 0).toNat % 128 ∈ uses

end FlashProve
