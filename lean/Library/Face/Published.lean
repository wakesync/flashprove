-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Published.lean: the numbers of FlashProve 0.16.0's six lines, with their values written out (some names of constants are
new here), and its definition HandsOutNoProof.
-/
import VerifiableInference.AtEveryRequest

set_option autoImplicit false
open VerifiableInference.AtEveryRequest (Request)
open scoped ENNReal
noncomputable section

namespace VerifiableInference

/-- The constant in the linear terms of the errors of soundness and binding. -/
def errorFactorPerQuery : ℕ := 16

/-- What FlashProve's errors add to the queries of the adversary and the parser. -/
def verifierQueryAllowance : ℕ := 2 ^ 23

/-- FlashProve's bound on the honest committer's and prover's hash queries. -/
def honestQueryBudget : ℕ := 2 ^ 48

/-- The soundness error, where t bounds the queries of the adversary and n those of the parser. -/
def soundnessErrorInQueries (t n : ℕ) : ℝ≥0∞ :=
  ((errorFactorPerQuery * (t + n + verifierQueryAllowance) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
    (((t + n + verifierQueryAllowance + 2) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256

/-- The binding error, where t bounds the queries of the committer and the opener together. -/
def bindingErrorInQueries (t : ℕ) : ℝ≥0∞ :=
  ((errorFactorPerQuery * (t + verifierQueryAllowance) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
    (((t + honestQueryBudget + verifierQueryAllowance + 2) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256

/-- The bound on the soundness error: about q / 2^124 + 2^-101 at q queries. -/
def finalSoundnessError (queries : ℕ) : ℝ≥0∞ := soundnessErrorInQueries queries 1

/-- The bound on the binding error: about q / 2^124 + 2^-100 at q queries. -/
def finalBindingError (queries : ℕ) : ℝ≥0∞ :=
  max (soundnessErrorInQueries queries verifierQueryAllowance) (bindingErrorInQueries queries)

/-- The bound on the statistical distance: 2^-154. -/
def finalZeroKnowledgeError : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ 154

/-- On every request that satisfies unserved, every value that the prover of the system returns with
nonzero probability satisfies isNoProof. -/
def HandsOutNoProof (system : ArgumentSystem) (unserved : system.Weights → Request → Prop)
    (isNoProof : system.Proof → Prop) : Prop :=
  ∀ (weights : system.Weights) (randomness : system.CommitmentRandomness) (request : Request)
    (hash : Hash) (form : system.Proof),
    unserved weights request →
      (system.prove weights randomness request.1 request.2).run hash form ≠ 0 → isNoProof form

end VerifiableInference
