-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/RoundValue.lean: the expected value under uniform coins.
-/
import Face.RoundByRound

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler
open VerifiableInference

/-- The expected value when each name gets 32 uniform bytes, under the same law as in chance. -/
def mean {Label : Type} (names : List Label) (value : List Bytes → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' digests, PMF.uniformOfFintype ({name // name ∈ names} → Digest) digests *
    value (names.attach.map fun name => digestBytes (digests name))

end FlashProve.Compiler
