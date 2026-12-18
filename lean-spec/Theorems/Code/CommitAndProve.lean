-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.CommitAndProve
import Proofs.Single.Same
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The commit-and-prove definition is equivalent to the implementation's.** Let an argument, an extractor, a simulator and errors be given, and copy them into the types of the implementation, at digests of $256$ bits.
The argument is a zero-knowledge commit-and-prove argument (`IsCommitAndProve`) if and only if it is one by the implementation's definition for a given extractor and simulator.
If so, it also meets the implementation's weaker definition. There some extractor and simulator must exist, and an environment always returns a pair, which it picks without the key, the queries and the draws in the view. Its simulator may depend on the argument. The claim follows from the equivalence above, as the implementation's first definition implies its weaker one. -/
theorem commitAndProveAsInImplementation {R Key Proof}
    (A : IndexedArgument R Key Proof)
    (E : IndexExtractor R Key Proof) (S : IndexSimulator R Key Proof)
    (α : ℝ≥0∞) (ε ζ : ℕ → ℕ → ℝ≥0∞) :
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
      CommitAndProve.IsZKCPArg R' A' α ε ζ) := by
  with_reducible_and_instances exact @Proved.commitAndProveAsInImplementation R Key Proof A E S α ε ζ

end Statements
