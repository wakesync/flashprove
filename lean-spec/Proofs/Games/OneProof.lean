-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.SoundOnRequests

/-! The games for one proof, which are steps toward the page's theorems. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def SoundWith (P : HolographicProtocol)
    (extractor : Commitment → Trace → Option P.Weights)
    (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries : ℕ) (State : Type)
    (committer : RandomizedAlgorithm (Commitment × State))
    (prover : State → RandomizedAlgorithm
      (List Token × List Token × P.Proof)),
    committer.QueryBound committerQueries →
    (∀ state, (prover state).QueryBound proverQueries) →
    Prob (do
        let ((commitment, state), trace) ← committer.withTrace
        let (prompt, output, proof) ← prover state
        let accepted ←
          (P.verify commitment prompt output proof).toRandomized
        pure (extractor commitment trace, prompt, output, accepted))
      {(extracted, prompt, output, accepted) |
        accepted = true ∧ ¬ ∃ weights, extracted = some weights ∧
          P.ValidOutput weights prompt output}
      ≤ ε (committerQueries + proverQueries)

end Statements
