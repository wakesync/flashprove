-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnRooms.lean: statement 5 over rooms with one simulator for all providers on the same plans, so that the rules that fill the tables are hidden too. -/
import KL.GlueRooms
import KL.GlueDrawn
import KL.FinalRoomsLearned
import KL.FinalShown
namespace KL.Final.Rooms
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open StatementLanguage (Learned Statement)
open scoped Classical
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
theorem Proof.alike [Lifetime] {provider other : rooms.Provider} (same : other.plans = provider.plans ∧ other.first = provider.first) : other.limits = provider.limits ∧ other.Renews = provider.Renews := by
  unfold Provider.limits Staff.Admitted Staff.Renews Staff.serves; rw [same.1, same.2]; exact ⟨rfl, rfl⟩
end KL.Final.Rooms
