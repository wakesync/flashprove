-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Safeguard.lean: the verdict on a text. Probes read the model's layers, the model answers a question appended to
the text, and a flag says whether a cap acted.
-/
import Face.LanguageModel

set_option autoImplicit false

namespace FlashProve
open Finset

/-- Which probes fired, whether the model answered the question with the all-clear word, and whether a cap acted. -/
structure Verdict where
  fired : List Bool
  (clear capped : Bool)

end FlashProve
