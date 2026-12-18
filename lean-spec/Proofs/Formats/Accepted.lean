-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalRoomsServe

/-! What the implementation's checks of files and plans say about the conditions on the secrets. -/

namespace Proofs.Formats
open KL KL.Final KL.Bridge KL.Ends KL.Klv

theorem formed {kinds} (rooms : Rooms kinds) {plans : rooms.Room → Scrolls} {first}
    (ok : (rooms.setup 0).Planned (plans 0) ∨ rooms.Planned plans first) :
    Formed (rooms.files 0).schedules (rooms.files 0).layout ∧ pairBlank (rooms.files 0).schedules (rooms.files 0).layout = [] := by
  rcases ok with ok | ok
  · exact Final.Proof.formed ok
  · obtain ⟨total, each⟩ := Rooms.Proof.sizes ok
    exact Rooms.Proof.formedAt (rooms.setup 0) (Bool.eq_false_iff.2 total ▸ (each 0).2)

end Proofs.Formats
