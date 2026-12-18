-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/IopStrip.lean: the size of a tree shape, and the option bytes.
-/
import Face.IopLayoutProver

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler
open VerifiableInference Iop

variable {Name α Secret Weights Safeguard Verdict : Type}

def TreeShape.size (shape : TreeShape) : Size := ⟨shape.leaves, shape.leafLength⟩

def optionBytes (first second : Bool) : Bytes := [first.toUInt8, second.toUInt8]

end FlashProve.Compiler
