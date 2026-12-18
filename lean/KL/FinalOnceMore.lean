-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceMore.lean: KL/FinalKeyedMore under keys for batch and one-time files. -/
import KL.FinalOnce
import KL.FinalKeyedMore
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve.Compiler
open VerifiableInference hiding finalSoundnessError finalBindingError soundnessErrorInQueries errorFactorPerQuery verifierQueryAllowance
open scoped ENNReal NNRat
attribute [local irreducible] PublicFiles.outer Rooms.outer
namespace Rooms.Once
variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (formed : rooms.FormedOnce)
include formed
/-- **1 and 2 of 0.16.0**, at its errors, for any prover. -/
theorem asPublished (prover : rooms.KeyedProver) (scoreClass : ℕ) (exact : scoreClass % 7 = 0) : let system := FlashProve0160.Bridge.toPublished (rooms.onceSystemAtClass prover scoreClass)
    FlashProve0160.Sound system FlashProve0160.finalSoundnessError ∧ FlashProve0160.SoundAndBinding system FlashProve0160.finalBindingError := Final.Keyed.Proof.published (soundAndBinding rooms formed prover scoreClass exact)
end Rooms.Once
end KL.Final
