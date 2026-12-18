-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseFinal.lean: lemmas on plainNoise and scoresUnder.
-/
import FaceProof.IdealNoiseTree

set_option autoImplicit false

namespace FlashProve.Final.Proof
open Finset IdealNoise

variable (mode : ℕ) (model : LanguageModel) {positions vocabulary : ℕ}

theorem plainNoise_eq (bits seed position word : ℕ) :
    plainNoise bits seed position word = noiseOfNumber bits (noiseNumber seed position word) := rfl

theorem scoresUnder_none (numbers : ReleasedNumbers) (text : List ℕ) (word : ℕ) :
    scoresUnder numbers model none text word = model.logits text (text.length - 1) word := by
  unfold scoresUnder
  rw [Option.elim_none, Nat.cast_zero, mul_zero, add_zero]

end FlashProve.Final.Proof
