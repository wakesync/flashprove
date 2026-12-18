-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.HonestService
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Chosen proof bounds.** A _chosen proof bound_ consists of a number of link proofs for each commitment, each of which renews its working copy, and a number of batches on each working copy. -/
structure ChosenProofBound where
  (links batches : ℕ)

/-! **Numbers of proving steps.** A bound $t$ on the number of proving steps is a natural number from $2^{22}$ to $2^{30}$. -/
abbrev StepCount : Type := Set.Icc (2 ^ 22 : ℕ) (2 ^ 30)

/-! **The zero-knowledge error with renewals.** For a bound $t$ on the proving steps and a number $b$, which is $2^{51}$ unless another is stated, the _error with renewals_ is $(b + 5 \cdot 2^{47})(t + 2^{18})^2 / 2^{228}$. -/
def renewalError (t : ℕ) (b : ℕ := 2 ^ 51) : ℝ≥0∞ :=
  (b + 5 * 2 ^ 47 : ℕ) * (t + 2 ^ 18) ^ 2 / 2 ^ 228

end Statements
