-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Oracle
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The soundness error for fixed protocols.** For protocols that are fixed before the hash function, the _soundness error_ at $n$ hash queries by a cheating prover is
$$\varepsilon(n) = \frac{n}{2^{128}} + \frac{47}{2^{125}} + \frac{16 (m + 1)(m + 2)}{2^{256}} + \frac{1}{2^{250}} + \frac{3}{5 \cdot 2^{125}}, \qquad m = n + 2^{55}.$$ -/
def finalSoundnessError (queries : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := (queries + 2 ^ 55 : ℕ)
  (queries : ℝ≥0∞) / 2 ^ 128 + 47 / 2 ^ 125 +
    16 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125

end Statements
