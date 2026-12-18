-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/Basics.lean: binding of a commitment alone.
-/
import VerifiableInference.SoundnessBindingAndZeroKnowledgeVariants

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference

/-- BindsWith, at a system that only commits. -/
def Binds {Secret Randomness : Type} (commit : Secret → Randomness → DeterministicOracleAlgorithm Commitment)
    (extractor : Commitment → QueryLog → Option Secret) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ sample, BindsWith ⟨Secret, Unit, fun _ => (), Randomness, Unit, fun _ _ => none, sample, commit, fun _ _ _ _ => .done (),
    fun _ _ _ _ => .done false⟩ extractor ε

end VerifiableInference
