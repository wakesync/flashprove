-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseNumerals.lean: slack256, for numeral bounds on idealBound.
-/
import FaceProof.IdealNoiseCertificate

set_option autoImplicit false
set_option exponentiation.threshold 100000

namespace FlashProve.IdealNoise
open Real

theorem slack256 : exp (1 / 192 + 1 / (64 * ((256 : ℕ) : ℝ))) ≤ ((1105321610496 : ℕ) : ℝ) / 2 ^ 40 :=
  exp_small_le_of (by norm_num) (by norm_num)

end FlashProve.IdealNoise
