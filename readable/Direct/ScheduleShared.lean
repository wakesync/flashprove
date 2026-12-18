-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The schedule of a batch whose requests share slots. -/
import Direct.ScheduleBatch
import Direct.SharingTold
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model
variable [Setting] [Booked] [M : Model] [S : Suits] {L : Starts} {Y : Sharing.V} (packed : M.packed) (admits : batch.admits L)
include packed admits
omit [Booked] in
theorem base_shared {x : Both} (h : Based (ends.branch.data ++ batch.layout L) x.W) : Ends.Model.Shared ends L x.W ∧ base L x :=
  have s := Ends.Model.shares.split (by simpa [packed] using S.ok) admits h
  ⟨s.1, ⟨s.2.mono (List.subset_append_left ..), s.1.layout, admits⟩, .shared s.1⟩
/-- **Requests that share slots, all bits shown.** -/
theorem schedules_shared (book : ∀ q ∈ booking, Booked.has q.1 q.2.1 q.2.2) (data : Coherent (ends.branch.data ++ batch.layout L))
    (all : M.unshown = [] ∧ M.terms.prompted = none) (h : LaidOut L Y) :
    SchedulesBy { ends.branch with data := ends.branch.data ++ batch.layout L }
      (pledged batch) (·.Rowed) (·.Shared L) (shortSchedule (Sharing.seating.V Y)) :=
  schedules_plain (runs_short book h.placing) data ⟨rfl, rfl⟩ (fun _ => And.right) h.seated all.2 (fun _ d =>
    (base_shared packed admits d).2)
    (fun d lt s => s.shared_iff (base_shared packed admits d).1 lt) fun d => unveil_shared (base_shared packed admits d).1 all
end Readable.Direct
