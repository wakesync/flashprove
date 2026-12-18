-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKitsSealedArgument.lean: statement 6 for sealed files of kits on one commitment to the weights. After KL/FinalSealedRoomsArgument. -/
import KL.FinalKitsSealed
import KL.WholeSealed
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Cards FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
namespace Beside
variable {J : Beside} (tables : J.Tables) (x : J.Secrets)
section
variable (sealer : DeterministicOracleAlgorithm J.Seal) (seating : J.Seating) (safeguards : J.Safeguards) {X : Type} (ask : X → ClientRequest) (copy : X → ℕ) (join : ClientRequest → ℕ → X)
/-- The bytes alone. -/
def bare : DeterministicOracleAlgorithm (Sets.Seal J.sets) := do pure (← sealer).1
end
end Beside
end KL.Final
