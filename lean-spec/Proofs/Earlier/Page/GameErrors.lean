-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Common
import Statements.Code.Earlier.Explicit
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Errors up to a fixed number of queries.** For a number $e$, the error $e$ _up to $2^{64}$ queries_ is $\zeta(t, t', k) = e$ if $t + t' \le 2^{64}$, and $1$ otherwise. -/
def upTo64 (e : ℝ≥0∞) (t t' _k : ℕ) : ℝ≥0∞ :=
  if t + t' ≤ 2 ^ 64 then e else 1

/-! **The errors of batch provers.** A statement on a number of proving steps and an error holds _with the errors of batch provers_ if it holds in these cases, up to $2^{64}$ queries (`upTo64`).

- For $N$ proving steps (`StepCount`) the error is the renewal error (`renewalError`) plus $5 N^2 / 2^{183}$.
- If there is no link proof, for $2^{15}$ proving steps the error is $2^{-146}$. -/
def HoldsWithBatchErrors
    (Holds : (steps : ℕ) → (ζ : (t t' k : ℕ) → ℝ≥0∞) → Prop)
    (links : ℕ) : Prop :=
  (∀ steps : StepCount,
    Holds steps (upTo64 (renewalError steps + 5 * steps ^ 2 / 2 ^ 183))) ∧
  (links = 0 → Holds (2 ^ 15) (upTo64 (1 / 2 ^ 146)))

end Statements
