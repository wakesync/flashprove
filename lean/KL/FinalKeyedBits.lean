-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedBits.lean: the errors under keys in bits. -/
import KL.FinalKeyedKits
import KL.PathsTight
import KL.FinalRootMore
import KL.FinalKeyedAny
open scoped ENNReal
/-- Under a root and under keys: a query counts twice; a check is 2^-119.44 and the twin 2^-119.09, with picked files 2^-119 and 2^-118.3. -/
theorem KL.Final.Keyed.errorsUnderRoot_le {queries checks : ℕ} (asked : queries < 2 ^ 64) (few : checks ≤ 2 ^ 15) : let bound (check rest : ℝ≥0∞) := 2 * queries / 2 ^ 128 + checks * check + rest
    withTwin keyedErrorForMany queries checks ≤ bound (47 / 2 ^ 125) (30 / 2 ^ 124) ∧ withAnyTwin errorForAnyFiles queries checks ≤ bound (1 / 2 ^ 119) (26 / 2 ^ 123) := by
  obtain ⟨-, -, a, b⟩ := Final.errorsUnderRoot_le asked few
  refine ⟨a, ?_⟩
  have split (n : ℕ) : (n / 2 ^ 119 : ℝ≥0∞) = 15 * n / 2 ^ 123 + n / 2 ^ 123 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]; ring
  have e : withAnyTwin errorForAnyFiles queries checks = errorAtAnySites 1 queries checks + checks / 2 ^ 123 := by
    simp only [errorAtAnySites, withAnyTwin, errorForAnyFiles, Final.errorForAnyFiles, split, Nat.cast_one, one_mul]; ring
  rw [e]; refine (add_le_add_left b _).trans_eq ?_
  dsimp only; rw [mul_one_div, split, ← mul_div_assoc (checks : ℝ≥0∞), mul_comm (checks : ℝ≥0∞)]; ring
