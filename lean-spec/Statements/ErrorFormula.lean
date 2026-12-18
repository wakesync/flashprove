-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.FinalStatements
import Statements.Renewals
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The general zero-knowledge error.** The _general zero-knowledge error_ for a number $b$, with $r$ renewal steps, $k$ proving steps and $n$ hash queries, is
$$\zeta_b(r, k, n) = \frac{k + r + 1}{2^{179}} + \frac{N M}{2^{255}} + \frac{(k + 4 r + 4) E (N + E)}{2^{379}} + \frac{(k + 2 r + 2)(2^{26} + 2)}{2^{368}} + \frac{1}{2^{250}},$$
where

- $N = n + 2^{54} + (r + 1)(2^{49} + 2^{26} + 11) + k (b + 5 \cdot 2^{47} + 2^{27} + 8)$,
- $M = (k + 8 r + 5)(2^{27} + 4) + 30 r + 12$, and
- $E = 3 (2^{24} + 1)(2^{48} + b + 2^{27})$. -/
def generalZeroKnowledgeError (b r k n : ℕ) : ℝ≥0∞ :=
  let N : ℝ≥0∞ :=
    n + 2 ^ 54 + (r + 1) * (2 ^ 49 + 2 ^ 26 + 11) +
      k * (b + 5 * 2 ^ 47 + 2 ^ 27 + 8)
  let M : ℝ≥0∞ := (k + 8 * r + 5) * (2 ^ 27 + 4) + 30 * r + 12
  let E : ℝ≥0∞ := 3 * (2 ^ 24 + 1) * (2 ^ 48 + b + 2 ^ 27)
  (k + r + 1) / 2 ^ 179 + N * M / 2 ^ 255 +
    (k + 4 * r + 4) * E * (N + E) / 2 ^ 379 +
    (k + 2 * r + 2) * (2 ^ 26 + 2) / 2 ^ 368 + 1 / 2 ^ 250

end Statements
