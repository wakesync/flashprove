-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRoomsRoots.lean: twin and bond over rooms. One check of them, on the files of any one room, serves all rooms. -/
import KL.FinalRoots
import KL.FinalRooms
namespace KL.Final.Rooms
open KL.Klv KL.Bridge KL.Bond KL.Cards FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
variable {shared : ℕ → Bool} (rooms : Rooms shared) (room : rooms.Room) (roots : Roots)
theorem Proof.rows : let T := (rooms.setup room).schedules; Reads rooms.extractor (·.1) T.model T.model.shape ∧ Reads rooms.safeguardExtractor (·.1) T.guard T.pair.bare := by
  intro T; obtain ⟨⟨a, b, -⟩, -⟩ := rooms.alike room
  rw [show T.pair.bare = (rooms.setup 0).schedules.pair.bare from ((rooms.alike room).secrets (rooms.settings room) false false).1.2, show T.model = _ from a, show T.guard = _ from b]; exact Final.Proof.rows (rooms.setup 0)
end KL.Final.Rooms
