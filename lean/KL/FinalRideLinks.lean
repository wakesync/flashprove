-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRideLinks.lean: statements 4 and 5 for a setup's service that shows roots and renews its copies. -/
import KL.FinalRideServe
import KL.RideLinkKit
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal
variable {setup : Setup} (provider : Provider setup) (shown : ∀ guard, Option (Tied provider guard)) (budget : LinkBudget) (safeguard : setup.Safeguard) (weights : setup.Weights)
namespace Provider
/-- Twin and bond begin differently, and a copy has room for so many batches and both, each counted with the most places that any of them reads. -/
def HasRoom (batches : ℕ) : Prop := (∀ a ∈ shown true, ∀ b ∈ shown false, a.root.papers.describe ≠ b.root.papers.describe) ∧ ∃ places,
  (Scrolls.opens setup.schedules.pair ≤ places ∧ ∀ guard, ∀ t ∈ shown guard, t.places ≤ places) ∧ places * (batches + 2) ≤ Scrolls.opens setup.schedules.pair * provider.plans.serves setup.schedules.pair
end Provider
end KL.Final
