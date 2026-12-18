-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseEnds.lean: outputsWithin is finite.
-/
import FaceProof.IdealNoiseFinal
import Face.Score
import FaceProof.NoiseTempered

set_option autoImplicit false

namespace FlashProve.Final.Proof
open Finset IdealNoise

variable (numbers : ReleasedNumbers) (model : LanguageModel) {positions vocabulary : ℕ}

theorem outputsWithin_finite (text : List ℕ) (n sumClass countClass : ℕ) : (outputsWithin numbers model text n sumClass countClass).Finite :=
  (lists model.usedVocabulary n).finite_toSet.subset fun _ h => mem_coe.2 (mem_lists.2 ⟨h.1, h.2.1⟩)

end FlashProve.Final.Proof
