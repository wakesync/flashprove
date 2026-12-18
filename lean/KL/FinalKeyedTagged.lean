-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedTagged.lean: provers and simulators where each batch hashes a tag of its index, before the index's openings are added. -/
import KL.TaggedTroupe
import KL.FinalOwnRoomsRoutine
import KL.FinalOwn
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
abbrev PublicFiles.taggedKernel (files : PublicFiles) : Spun p128 := files.kernel.tagged files.schedules.describe.length
/-- Batches and renewals at these modes. -/
abbrev turnsAt (Mode : Type) : Interface := (proofsOnly Mode (List ProofFiles) ℕ).withLinks (List ProofFiles)
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
abbrev fronts (rooms : Rooms kinds) (room : rooms.Room) : ℕ := (rooms.files room).schedules.describe.length
abbrev Staff.tagged (staff : rooms.Staff) : Troupe p128 rooms.Room := staff.troupe.tagged rooms.fronts
abbrev Staff.someTagged (staff : rooms.Staff) : staff.tagged.Mode := ⟨staff.somePlaces.1, staff.somePlaces.2, someTag⟩
abbrev Routine.tagged {staff : rooms.Staff} {safeguard weights} (routine : Routine staff safeguard weights) : Troupe p128 rooms.Room := routine.troupe.tagged rooms.fronts
end Rooms

/-! ## Proofs -/

namespace Keyed.Proof
open Final.Proof
section
variable {setup : Setup} (formed : setup.Formed) (provider standIn : Provider setup) (same : standIn.plans = provider.plans) {safeguard : setup.Safeguard} {weights : setup.Weights}
  (routine : Routine setup provider.plans safeguard weights)
theorem plansFree : provider.planned.unkeyed := honest_unkeyed (planned provider)
include formed
theorem ready : let S := setup.taggedKernel; (S.passes ∧ S.Settled ∧ S.Rights ∧ 0 < S.classes) ∧ S.Planned provider.planned (provider.tables.tagged _) provider.plans.certs provider.plans.tails :=
  have c := Spun.vouched_tagged (front := setup.schedules.describe.length) (checked setup.accepted).1 formed.free formed.none; have k := Final.Proof.ready provider
  ⟨⟨c.passes, Spun.settled c, ⟨fun s => (c.forces s).2.2, c.blind⟩, k.1.2.2.2⟩, k.2.tagged formed.free (plansFree provider)⟩
end
section
open Rooms Rooms.Proof
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.Formed) (staff : rooms.Staff)
theorem roomPlansFree (i) : (staff.planned i).unkeyed := honest_unkeyed (Rooms.Proof.parts ((Rooms.Proof.sizes staff.accepted).2 i).2).2.1
include formed
theorem roomsFree (i) : (staff.troupe.room i).toPair.unkeyed ∧ (staff.troupe.room i).Unfilled := by rw [Rooms.Proof.own]; exact ⟨(formed i).1.free, (formed i).1.none⟩
theorem steady : let C := staff.tagged; let links i := (staff.plans i).links (rooms.files i).schedules.pair
    C.best.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.best.atLink (links 0) links).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) :=
  Troupe.best_tagged (roomsFree formed staff · |>.1) (Rooms.Proof.steady staff).1 (roomsFree formed staff · |>.2)
theorem fits (x i m tag l) : staff.tagged.Fits x ⟨i, m, tag⟩ l ↔ staff.troupe.Fits x ⟨i, m⟩ l := Troupe.fits_tagged (roomsFree formed staff · |>.1) (roomPlansFree staff) ..
theorem idle (m) : staff.tagged.Fits staff.blank m [] := (fits formed staff ..).2 (Rooms.Proof.idle staff _)
end
end Keyed.Proof
end KL.Final
