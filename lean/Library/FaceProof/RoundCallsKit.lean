-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundCallsKit.lean: a fact on the bytes of inputs, for the second budget.
-/
import Face.RoundCalls
import FaceProof.RoundGame

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

theorem endsInUse_bytes {uses : List ℕ} (zero : 0 ∉ uses) (y : Bytes) : EndsInUse uses (bitsOfBytes y) ↔ use y ∈ uses := by
  constructor
  · rintro ⟨b, e, odd, m⟩
    obtain rfl : y = b := bitsOfBytes_injective (show bitsOfBytes y = bitsOfBytes b from e)
    rwa [use, if_neg (by omega)]
  · intro m
    have odd : y.length % 2 = 1 := by
      by_contra n
      rw [use, if_pos (by omega)] at m
      exact zero m
    exact ⟨y, rfl, odd, by rwa [use, if_neg (by omega)] at m⟩

end FlashProve.Compiler
