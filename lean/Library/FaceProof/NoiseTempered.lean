-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/NoiseTempered.lean: keys, in the Face's own words (Face/Noise). A key is no seed, list or claim.
-/
import Face.Noise

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace FlashProve

/-! ## Keys -/

theorem IsKey.noiseNumber {number : Nat} (_ : IsKey number) (position word : Nat) :
    noiseNumber number position word = hashedNumber (keyIn number) position word := rfl

end FlashProve
