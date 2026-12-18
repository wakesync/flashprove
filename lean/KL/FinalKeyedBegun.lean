-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedBegun.lean: statements 4 and 5 under keys for kits that are begun at any turn, from a list fixed ahead. -/
import KL.FinalKeyedKitsRoutine
import KL.RecastBegun
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {J : Beside}
/-- keyedTurns Unit, as files written anew. -/
abbrev keyedFace : Interface := (Ride.Linked Unit ℕ).as Unit (List ProofFiles) (keyedTurns Unit).BatchFile
variable (J) in
abbrev keyedInterfaceBegun : Interface := keyedFace.begun fun kit => Option (J.member kit).Places
end KL.Final.Beside
