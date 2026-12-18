-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalKeyedRooms

/-! The implementation's zero knowledge before scoring, with room for one more hash query a batch, which the page's receipts need. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Prover
open KL KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference

section
variable {setup : Setup} (provider : Provider setup)

/-- A provider's provers with tags, and with the page's table of salts, which is larger than the implementation's. -/
abbrev wideProvers := setup.taggedKernel.dressed provider.planned (provider.tables.tagged _) (provider.somePlaces, someTag) (2 ^ 26)
abbrev wideRenewals := setup.taggedKernel.later provider.planned (provider.tables.tagged _) (provider.plans.links setup.schedules.pair) (provider.somePlaces, someTag) (2 ^ 26)
end

section
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (staff : rooms.Staff)

abbrev staffProvers := Cards.Rooms.honestSide staff.tagged staff.someTagged staff.blank
abbrev staffRenewals := Cards.Rooms.renewals staff.tagged staff.links staff.someTagged staff.blank
end

/-- The error under keys: what is added to the files counts as queries. -/
def keyedBound (links k q most : ℕ) : ℝ≥0∞ := linkBound links k (q + k * (5 * 2 ^ 47 + 4) + 2 ^ 54) most + 1 / 2 ^ 250

end Proofs.Prover
