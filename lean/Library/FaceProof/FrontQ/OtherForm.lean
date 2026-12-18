-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FrontQ/OtherForm.lean: the lemma asks_commitment.
-/
import FaceProof.RoundSplice

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Name Name' Secret Secret' : Type} {h : Hash} {H : Log} {X : Bytes → List Dig}

theorem asks_commitment (part : Committed Name Secret) (h : Hash) (root : Bytes) :
    asks h (part.commitment root) = asks h part.fileHashes ++ [part.input h root] := by
  simp only [Committed.commitment, asks_bind, asks_digestOf]; rfl

end FlashProve.Compiler
