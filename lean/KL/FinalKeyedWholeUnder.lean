-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedWholeUnder.lean: the argument for kits under keys whose files are first sealed under the hash function of the game; routines are tables. After KL/FinalKeyedWhole and FinalOwnKitsSealed. -/
import KL.FinalKeyedWhole
import KL.FinalKeyedKitsSealed
import KL.FinalKeyedSetsSealed
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
variable {J : Beside}
namespace Proof
variable {seating : J.Seating} {X : Type} {ask : X → ClientRequest} {copy : X → ℕ} {V : Commitment → X → Sets.KeyedProof J.sets → OracleAlgorithm 256 Bool}
section
variable {x : J.Secrets} (routines : Routines x) (bytes : J.Seal)
abbrev sidesUnder := Troupe.sides (fun kit => (J.site kit).provider.toStaff.tagged.named (namesTagged bytes kit)) (J.site · |>.provider.links) (J.site · |>.provider.toStaff.someTagged)
end
end Proof
end KL.Final.Beside
