-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/TieIop/Core.lean: the draw of the point as a spot.
-/
import FaceProof.LinkRound

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {h : Hash} {H : Log}

section shown
variable {Name Secret : Type} [DecidableEq Name] {part : Committed Name Secret}

/-- The draw of the point as a spot. -/
def Committed.pointSpot (part : Committed Name Secret) (Sep : Oracle → Bytes → Prop) (sampleError : ℝ≥0∞) (L : Log) (x : Bytes) : Spot Name :=
  ⟨Bytes, Sep (oracleAt L part.anchor.2 (digAt x part.pointAt)), sampling Name, [], [sampleError]⟩
end shown

end FlashProve.Compiler
