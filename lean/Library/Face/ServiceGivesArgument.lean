-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/ServiceGivesArgument.lean: general statements that lead to the definitions of FlashProve 0.16.0 on an argument system: to Sound and SoundAndBinding from
soundness for a relation. No protocol is named.
-/
import FaceProof.ServiceGivesArgument

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference
open AtEveryRequest (WithinBudget)

section
variable {system : ArgumentSystem} {extractor : Commitment → QueryLog → Option system.Weights}
  {relation : system.Weights → List Token → List Token → Prop} {ε : ℕ → ℝ≥0∞}

/-- Soundness for a relation that holds only of the model's outputs gives Sound, with the same error. -/
theorem sound_of_soundForWith (sound : SoundForWith system extractor relation ε)
    (onlyModelOutputs : ∀ weights prompt output, relation weights prompt output → system.IsModelOutput weights prompt output) :
    Sound system ε :=
  (sound_iff_soundFor system ε).2 ⟨extractor, Proof.soundForWith_mono sound onlyModelOutputs⟩

/-- With binding to the same extractor it gives SoundAndBinding. -/
theorem soundAndBinding_of_soundForWith (sound : SoundForWith system extractor relation ε) (binds : BindsWith system extractor ε)
    (onlyModelOutputs : ∀ weights prompt output, relation weights prompt output → system.IsModelOutput weights prompt output) :
    SoundAndBinding system ε :=
  Proof.soundAndBinding_of (Proof.soundForWith_mono sound onlyModelOutputs) binds

end
end VerifiableInference
