-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SetupError.lean: the error of the setup, apart from that of a proof. -/
import KL.Index
import KL.Law
namespace KL
open scoped ENNReal NNRat
/-- **The error of the setup**: the chance that some listed check matrix lacks its distance (Listed.rare). Neither queries nor checks multiply it. Top statements count it again for a root, set or site; once: KL/FinalSetup. -/
noncomputable def setupError : ℝ≥0∞ := 3 / 5 / 2 ^ 125
/-- The same with a margin, 2^-124 in all: what klv allows a program's own count of its matrices. Some proofs pay small terms of a search or a check out of the margin, so it is no error of the setup alone. -/
noncomputable def stringError : ℝ≥0∞ := 7 / 5 / 2 ^ 125 + setupError
theorem up_strung : up strung = stringError := by
  rw [show strung = 7 / 5 / 2 ^ 125 + 3 / 5 / 2 ^ 125 by norm_num, up_add]; simp [up, stringError, setupError]
theorem setup_le_string : setupError ≤ stringError := le_add_self
theorem margin_le_string {a : ℚ≥0} (h : a ≤ 7 / 5 / 2 ^ 125) : up a + setupError ≤ stringError := add_le_add_left ((up_mono h).trans_eq (by simp [up])) _
end KL
