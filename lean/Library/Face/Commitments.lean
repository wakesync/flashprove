-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Commitments.lean: a protocol without its batches.
-/
import Face.Compiler

set_option autoImplicit false

namespace FlashProve.Compiler

variable {Weights Safeguard Verdict : Type}

/-- The protocol without its batches. -/
def Protocol.commitments (protocol : Protocol Weights Safeguard Verdict) : Protocol Weights Safeguard Verdict :=
  { protocol with
    Outcome := Unit, Proof := ProofFiles, files := id, configuration := [], label := "", slots := 0, prompts := ⟨id, fun _ => [], id⟩
    rounds := fun _ _ _ _ => .reject, maskLength := fun _ => 0, holds := fun _ _ _ _ _ _ _ => false, verdictMaskLength := 0
    verdict := fun _ _ _ => none }

end FlashProve.Compiler
