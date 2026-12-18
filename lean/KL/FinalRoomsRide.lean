-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRoomsRide.lean: statements 4 and 5 over rooms, with roots in the same view: one twin and one bond for all rooms, renewals, drawn tables and keys. -/
import KL.FinalRoomsKeys
import KL.RideTroupe
import KL.RideJoined
noncomputable section
namespace KL.Final.Rooms
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
variable (rooms) in
/-- As Final.Tied, on the files and plans of room 0. The check for a place beside the batches passes at every room. -/
structure Tied (base : Scrolls) (guard : Bool) where
  root : Bond.Root
  plans : Scrolls
  request : List Token × List Token
  accepted : (root.ahead (rooms.files 0).schedules (rooms.files 0).layout guard ()).isSome
  planned : root.planned (rooms.files 0).schedules guard base plans (tier (root.on (rooms.files 0).schedules guard).pair)
  beside : ∀ room, root.beside (rooms.files room).schedules guard request
  rows : rooms.Weights × rooms.Safeguard → Rows
  equal : ∀ x, clip (root.half guard).shape (rows x) = rows x ∧ if guard then Bond.Equal root.pairs (rows x) x.2.1 else Bond.Equal root.pairs x.1.1 (rows x)
/-- The check under roots says yes, without links, on the files of each room at which the texts pass; for a safeguard's bond, of those with room 0's index. -/
def Tied.Takes {base guard} (t : rooms.Tied base guard) (hash : Hash) (y : Commitment × ProofFiles × Bytes) : Prop := let ids := order guard (y.1, y.2.1.safeguardCommitment)
  ∀ room, (guard → t.root.on (rooms.files 0).schedules guard = t.root.on (rooms.files room).schedules guard) → (t.root.ahead (rooms.files room).schedules (rooms.files room).layout guard ()).isSome →
    (compares (rooms.setup room) (some t.root) guard ids.1 ids.2 (t.request.1, t.request.2, (y.2.1, none, none), [y.2.2])).evaluate hash = true
theorem Proof.on_eq {R : Bond.Root} {guard room} (same : guard = true → R.on (rooms.files 0).schedules guard = R.on (rooms.files room).schedules guard) : R.on (rooms.files 0).schedules guard = R.on (rooms.files room).schedules guard := by
  cases guard; swap; · exact same rfl
  simp only [Bond.Root.on, (rooms.alike room).programs.1, Bool.false_eq_true, if_false]
namespace Staff
variable (staff : rooms.Staff) (shown : ∀ guard, Option (rooms.Tied (staff.plans 0) guard)) (budget : LinkBudget)
def footing : Footing (rooms.setup 0) := ⟨staff.plans 0, staff.tables, staff.meets, (honest_plain (S := (rooms.setup 0).kernel) (Proof.parts ((Proof.sizes staff.accepted).2 0).2).2.1 rfl rfl rfl).1.1⟩
def joined {guard} (t : rooms.Tied (staff.plans 0) guard) : Joined staff.footing guard := ⟨t.root, t.plans, t.request, t.accepted, t.planned, t.beside 0, t.rows, t.equal⟩
abbrev ties := [false, true].filter (shown · |>.isSome)
abbrev tie (i : {g // g ∈ staff.ties shown}) := (shown i.1).get (List.mem_filter.1 i.2).2
def riding (i : {g // g ∈ staff.ties shown}) : Ridden p128 staff.troupe.best.Secrets (staff.troupe.best.S.Both staff.troupe.best.H) := (staff.joined (staff.tie shown i)).ridden
/-- Twin and bond begin with different bytes. They count as two batches on each copy, and each batch with the most places that any of them reads. -/
def Leaves : Prop := let opens := Scrolls.opens (rooms.files 0).schedules.pair
  (∀ a ∈ shown true, ∀ b ∈ shown false, a.root.papers.describe ≠ b.root.papers.describe) ∧
  ∃ places, (opens ≤ places ∧ ∀ guard, ∀ t ∈ shown guard, Scrolls.opens (t.root.on (rooms.files 0).schedules guard).pair ≤ places) ∧ places * (budget.batches + 2) ≤ opens * staff.serves
end Staff
variable (provider : rooms.Provider) (shown : ∀ guard, Option (rooms.Tied (provider.plans 0) guard)) (budget : LinkBudget) (safeguard : rooms.Safeguard) (weights : rooms.Weights)
namespace Proof
theorem work (i) : let C := provider.troupe.best; 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53 :=
  have cost {T X proofs} (h : honest T X proofs (2 ^ 51)) : let S := T.pair; 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 ≤ 2 ^ 53 :=
    le_trans (by unfold Pair.batchEffort; omega) (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).2).2.2.1
  (Nat.add_le_add_right (Nat.add_le_add_left (congrArg (·.counts.sum) (rooms.alike i).programs.2.2 : (rooms.files i).schedules.index.counts.sum = (rooms.files 0).schedules.index.counts.sum).ge _) _).trans (cost (parts ((sizes provider.accepted).2 i).2).2.1)
end Proof
end KL.Final.Rooms
