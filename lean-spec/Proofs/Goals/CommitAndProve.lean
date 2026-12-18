-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.CommitAndProve
import Proofs.Earlier.Argument
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.commitAndProveAsInImplementation : Prop :=
  ∀ {R Key Proof}
    (A : IndexedArgument R Key Proof)
    (E : IndexExtractor R Key Proof) (S : IndexSimulator R Key Proof)
    (α : ℝ≥0∞) (ε ζ : ℕ → ℕ → ℝ≥0∞),
    let R' : CommitAndProve.IndexedRelation .. :=
      ⟨R.Holds, R.publicParameters⟩
    let A' : CommitAndProve.Argument .. :=
      ⟨fun i => (A.commit i).asOracleAlgorithm,
        fun key x u => (A.prove key x u).asOracleAlgorithm,
        fun key x proof => (A.verify key x proof).asOracleAlgorithm⟩
    (IsCommitAndProve A E S α ε ζ ↔
      CommitAndProve.IsZKCPArgWith R' A' ⟨E.index, E.witness⟩
        ⟨S.State, S.start, S.answerQuery, S.simulateProof⟩ α ε ζ) ∧
    (IsCommitAndProve A E S α ε ζ →
      CommitAndProve.IsZKCPArg R' A' α ε ζ)

end Statements
