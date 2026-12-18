-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Leak.lean: what the verifier learns of one slot of a batch.
-/
import Face.Service
import Face.Reply
import Face.Safeguard

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace FlashProve
open VerifiableInference

variable {Mode : Type} (rule : Mode → ReplyRule) (M : LanguageModel)

/-- What the verifier learns of one slot of a batch. The marks say that the slot's request is not well formed, or that it is well
formed and its output is no reply. -/
structure SlotReport where
  verdict : Option Verdict
  patternBits : List Bool
  (illFormed refused : Bool)

end FlashProve
