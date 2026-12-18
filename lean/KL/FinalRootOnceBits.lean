-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootOnceBits.lean: under a root and all keys, the errors in bits. After KL/FinalRootMore. -/
import KL.FinalRootOnce
open KL KL.Final KL.Cards FlashProve FlashProve.Compiler
open scoped ENNReal
/-- A query counts twice; the error of a check is 2^-119.44, and that of the twin under a key 2^-119.04. With picked files these numbers stay the same (Keyed.errorsUnderRoot_le). -/
theorem KL.Final.Once.errorsUnderRoot_le {queries checks : ℕ} (asked : queries < 2 ^ 64) (few : checks ≤ 2 ^ 15) :
    withTwinOnce keyedErrorForMany queries checks ≤ 2 * queries / 2 ^ 128 + checks * (47 / 2 ^ 125) + 31 / 2 ^ 124 := by
  have c {n m : ℕ} (le : n ≤ m) : collisionError n ≤ collisionError m := Rooted.grows.2 le
  have a : collisionError (queries + 1 + checks * 2 ^ 49) ≤ collisionError (2 ^ 65) := c (by omega)
  have b : collisionError (queries + 1 + 2 ^ 49) ≤ collisionError (2 ^ 64 + 2 ^ 49) := c (by omega); have d : collisionError queries ≤ collisionError (2 ^ 64) := c asked.le
  simp only [withTwinOnce, twinError, keyedErrorForMany, stringError, setupError]
  grw [a, b, d]
  unfold collisionError; rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  push_cast; ring_nf; linarith
