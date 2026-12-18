-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.BatchNames
import Statements.Digests
import Statements.FinalStatements
import Statements.Framings
import Statements.ProgramFiles
import Statements.Steps
import KL.EvalOuter
import KL.FinalRule
import KL.MemberKit
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The error for many proofs.** The _error for many proofs_ at $n$ hash queries by a cheating prover and $k$ proofs is
$$\frac{n}{2^{128}} + \frac{k}{2^{119}} + \frac{32 (m + 1)(m + 2)}{2^{256}} + \frac{1}{2^{250}} + \frac{3}{5 \cdot 2^{125}},$$
where $m = n + 2^{49} k$. -/
def errorForAnyProtocol (n k : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := (n + 2 ^ 49 * k : ℕ)
  (n : ℝ≥0∞) / 2 ^ 128 + k / 2 ^ 119 +
    32 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125

/-! **The binding error for any protocol.** The _binding error for any protocol_ is the sum of the third and fourth summands of `errorForAnyProtocol` at $k = 1$. -/
def bindingErrorForAnyProtocol (n : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := (n + 2 ^ 49 : ℕ)
  32 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250

end Statements
