-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/CompiledService.lean: for the service as a machine around the compiled prover, see Face/CompilerService.
-/
import Face.CompilerService
import VerifiableInference.LabelledZeroKnowledgeTools
import Face.CompilerSkip
import FaceProof.CountGaps
import FaceProof.CompilerBase

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace FlashProve.Final
open VerifiableInference Compiler

export Compiler (receipt)

end FlashProve.Final
