-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRoomsCount.lean: soundness at the count over rooms (2^-120 a check, where the program's count on each room's files is 15/2^124 or less; the rooms add their collisions), and statement 6 over rooms at that error.
The premise counted asks each room's kept count to be 15/2^124 (about 2^-120.09) or less. That is stricter than what acceptance gives (credited ≤ perCheck = 23/2^124), and no set of real rooms is shown here to meet it. -/
import KL.FinalRoomsServe
namespace KL.Final.Rooms.Proof
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
theorem bounded_mono {S : KL.Pair} {round total total' : ℚ≥0} (h : S.bounded round total) (le : total ≤ total') : S.bounded round total' := by
  unfold KL.Pair.bounded at h ⊢; simp only [decide_eq_true_eq] at h ⊢
  exact fun a a' b b' c => (h a a' b b' c).imp_right (·.trans le)
/-- The kept count of each room bounds its kernel's count. -/
theorem countedBy (counted : ∀ room, ∃ ready : Klv.Ready, (rooms.setup room).ahead () = some ready ∧ ready.credited (rooms.setup room).schedules ≤ 15 / 2 ^ 124) (room) :
    (rooms.setup room).kernel.bounded (1 / 2 ^ 128) (15 / 2 ^ 124) :=
  let ⟨_, kept, le⟩ := counted room
  bounded_mono (credited_ok (before_ok (Final.Proof.ahead_eq _ ▸ kept :)).1).1 le
end KL.Final.Rooms.Proof
