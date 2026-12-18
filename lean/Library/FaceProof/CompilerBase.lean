-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/CompilerBase.lean: a lemma on the compiler's bytes.
-/
import Plain.K.CReal
import FaceProof.WorkEnd
import FaceProof.SimulatorUncached_0
import Face.SimulatorFacts

noncomputable section
set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference HashCore

variable {α β : Type} (h : Hash)

variable (file : Bytes)

/-! ## Bytes -/

theorem digestOf_eq (x : Bytes) : digestOf x = .query (bitsOfBytes x) .done := rfl

end FlashProve.Compiler
