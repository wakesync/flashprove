-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Closeness/Hide/CloseB.lean: bytes, counted.
-/
import HashCoreProof.RS.List
import HashCoreProof.RS.Tight
import HashCoreProof.FS.Phases
import VerifiableInference.SoundnessBindingAndZeroKnowledgeVariants
import HashCoreProof.ZK.Lift
import Mathlib.Data.List.SplitOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical ENNReal
open HashCore.ZK Prob VerifiableInference

namespace Closeness.Hide
open HashCore (Bytes Dig bitsOfBytes digOfDigest)

/-- Bytes, counted. -/
def u8 : UInt8 ≃ Fin 256 := ⟨UInt8.toFin, UInt8.ofFin, fun _ => rfl, fun _ => rfl⟩
instance : Fintype UInt8 := Fintype.ofEquiv _ u8.symm
instance : Nonempty UInt8 := ⟨0⟩

end Closeness.Hide
