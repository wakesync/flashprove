-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Preprocessing
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Stable extractors.** An algorithm _announces_ a digest by querying the hash function at it, so that the query log shows when the digest was fixed. An extractor $\mathcal E$, which reads a digest and a query log, is _stable_ with error $\delta$ if the following holds for every algorithm with at most $n$ hash queries. Let $Q$ be its query log.
With probability at most $\delta(n)$, some digest $C$ is announced in a prefix $Q'$ of $Q$ with $\mathcal E(C, Q') \ne \mathcal E(C, Q)$. -/
def IsStable {Found : Type} (extractor : Commitment → Trace → Found)
    (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (algorithm : RandomizedAlgorithm Unit),
    algorithm.QueryBound n →
    Prob algorithm.withTrace
      {(_, Q) | ∃ C, ∃ Q' : Trace, Q' <+: Q ∧ List.ofFn C ∈ Q'.queries ∧
        extractor C Q' ≠ extractor C Q} ≤ δ n

end Statements
