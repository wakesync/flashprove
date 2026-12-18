-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Notion
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Rarely fooled checks.** Take a family of indexers, a check of _candidate forgeries_, which may read the keys and commitments, and a condition that says which candidate forgeries are _wrong_ for commitments and a query log. The check is _rarely fooled_ with error $\varepsilon$ if the following holds.
Take a parameter-choosing adversary (`ParameterAdversary`) with $n_0$ and $n_1$ queries, whose second choice consists of commitments and a cheating prover, which makes at most $n_2$ queries and returns a candidate forgery.
The adversary runs, with query log $Q$, then the prover, and then the check. With probability at most $\varepsilon(n_0 + n_1 + n_2)$ (`Prob`), the check passes and the candidate forgery is wrong for the commitments and $Q$. -/
def RarelyFooled {Parameters Commitments : Type}
    {Keys Answer : Parameters → Type}
    (index : ∀ x, DeterministicAlgorithm (Option (Keys x)))
    (ε : ℕ → ℝ≥0∞)
    (check : ∀ x, Keys x → Commitments → Answer x →
      DeterministicAlgorithm Bool)
    (Wrong : ∀ x, Commitments → Trace → Answer x → Prop) : Prop :=
  ∀ (n₀ n₁ n₂ : ℕ) (chooser : ParameterAdversary Keys
      (fun x => Commitments × Bounded n₂ (Answer x)) n₀ n₁),
    Prob (do
        let (some ⟨x, keys, C, prover⟩, Q) ← chooser.run index
          | pure False
        let answer ← prover.val
        let passes ← (check x keys C answer).toRandomized
        pure (passes = true ∧ Wrong x C Q answer))
      {won | won} ≤ ε (n₀ + n₁ + n₂)

end Statements
