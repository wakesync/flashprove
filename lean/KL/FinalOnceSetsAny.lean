-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceSetsAny.lean: statement 22 for kits on one commitment to the weights, under all keys. -/
import KL.FinalSetsAny
import KL.FinalOnceAny
noncomputable section
namespace KL.Final.Sets.Once
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- The files of a room of a kit, in the form that keys ask. -/
abbrev Brings := {brought : Brought sets // brought.files.FormedOnce ∧ brought.files.Unlisted}
end KL.Final.Sets.Once
