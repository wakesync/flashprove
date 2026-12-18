-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Protocols

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **The errors of batch provers.** Let $\varphi(N, e)$ be a statement on a number $N \in \mathbb N$ of proving steps and an error $e \in [0, \infty]$, and $l \in \mathbb N$ a number of link proofs. Let $e_{\mathsf{ren}}(N)$ be the error with renewals at $N$ (`renewalError`). Then $\varphi$ holds _with the errors of batch provers_ at $l$ link proofs if $\varphi(N, e)$ holds for
$$\begin{array}{ll}
e = e_{\mathsf{ren}}(N) + 5 N^2 / 2^{183} & \text{and all } N \text{ with } 2^{22} \le N \le 2^{30}, \\
e = 2^{-146} & \text{and } N = 2^{15}\text{, if } l = 0
\end{array}$$
(`StepCount`). -/
def HoldsWithBatchErrors
    (Holds : (steps : ℕ) → (error : ℝ≥0∞) → Prop) (links : ℕ) : Prop :=
  (∀ steps : StepCount,
    Holds steps (renewalError steps + 5 * steps ^ 2 / 2 ^ 183)) ∧
  (links = 0 → Holds (2 ^ 15) (1 / 2 ^ 146))

end Statements.Surface
