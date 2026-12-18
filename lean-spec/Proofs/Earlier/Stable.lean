-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Stable
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Checks that are rarely fooled, for fixed parameters.** This is the experiment of `PreprocessingArgument.RarelyFooled` for public parameters that are fixed before the hash function is drawn. Let an indexer be given, a check of answers, which reads a _named_ value, and a condition that says which answers are _wrong_ at this value and a query log. The check is _rarely fooled_ with error $\varepsilon$ if the following holds.
Let a cheating committer be given the keys, make at most $n$ hash queries, and return the named value and a state. Let a cheating prover be given the state, make at most $n'$ hash queries, and return an answer.
The indexer runs, then the committer, then the prover, and then the check. Let $Q$ be the query log of the indexer and the committer.
With probability at most $\varepsilon(n + n')$ (`Prob`), the check passes and the answer is wrong at the named value and $Q$. -/
def RarelyFooledAfter {Keys Named Answer : Type}
    (index : RandomizedAlgorithm Keys) (ε : ℕ → ℝ≥0∞)
    (check : Named → Answer → DeterministicAlgorithm Bool)
    (Wrong : Named → Trace → Answer → Prop) : Prop :=
  ∀ (n n' : ℕ) (State : Type)
    (committer : Keys → RandomizedAlgorithm (Named × State))
    (prover : State → RandomizedAlgorithm Answer),
    (∀ keys, (committer keys).QueryBound n) →
    (∀ state, (prover state).QueryBound n') →
    Prob (do
        let (keys, Q₀) ← index.withTrace
        let ((named, state), Q₁) ← (committer keys).withTrace
        let answer ← prover state
        let passes ← (check named answer).toRandomized
        pure (passes ∧ Wrong named (Q₀ ++ Q₁) answer))
      {won | won} ≤ ε (n + n')

end Statements
