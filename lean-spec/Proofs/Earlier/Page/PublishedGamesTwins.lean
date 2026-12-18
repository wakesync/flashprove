-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGames
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Knowledge soundness of same-weights proofs.** -/
def ExplicitSameWeights.KnowledgeSound (T : ExplicitSameWeights)
    (E X : Commitment → Trace → Option KL.Eval.LanguageModel)
    (ε : (tC tP k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit (Commitment × Commitment)
      tC (BoundedAdaptive tP k
        (T.iop.BatchLayout × ProofRequest × ProofStrings × Bytes) Bool)),
    Prob (do
        let (((C, C₀), state), tr) ← (adversary.committer ()).val.withTrace
        let responses ← (adversary.prover state).val.run (T.accepts C C₀)
        pure (∃ π, (π, true) ∈ responses ∧ ¬ ∃ M ∈ X C₀ tr, M ∈ E C tr))
      {won | won} ≤ ε tC tP k

/-! **Knowledge soundness of requests under a reference commitment.** -/
def ExplicitSameWeights.KnowledgeSoundForRequests (T : ExplicitSameWeights)
    (P : HolographicProtocol) (s : KL.Dsl.Spec)
    (X : Commitment → Trace → Option KL.Eval.LanguageModel)
    (E' : Commitment → Trace → Option KL.Eval.ConstraintSet)
    (ε : (tC tP k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit
      ((Commitment × Commitment × Commitment) ×
        T.iop.BatchLayout × ProofRequest × ProofStrings × Bytes)
      tC (BoundedAdaptive tP k (ProofRequest × P.Proof × Bytes) Bool)),
    let respond C₀ C C' π₀ :
        ProofRequest × P.Proof × Bytes → DeterministicAlgorithm Bool
      | (r, proof, opening) => do
        pure ((← T.accepts C C₀ π₀) &&
          (← decides (P.checkAll C C' r proof opening)))
    Prob (do
        let ((((C₀, C, C'), π₀), state), tr) ←
          (adversary.committer ()).val.withTrace
        let responses ← (adversary.prover state).val.run (respond C₀ C C' π₀)
        pure (∃ r proof opening, ((r, proof, opening), true) ∈ responses ∧
          ¬ ∃ M ∈ X C₀ tr, ∃ B ∈ E' C' tr,
            ∃ x, encode s x = r ∧ classRelation.Holds s M B x))
      {won | won} ≤ ε tC tP k

/-! **The knowledge error under a reference commitment.** -/
def knowledgeErrorUnderReference (tC tP k : ℕ) : ℝ≥0∞ :=
  knowledgeErrorForMany 1 tC tP k + knowledgeErrorForMany 1 tC tP 1

end Statements
