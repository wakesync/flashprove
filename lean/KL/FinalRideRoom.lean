-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRideRoom.lean: the limit that klo plans prints gives the room that hiding beside roots asks. -/
import KL.BondMain
import KL.FinalRideLinks
import KL.FinalRestored
import KL.FinalRoomsRide
namespace KL.Final
open KL.Klv KL.Bond
theorem Proof.places {α : Bool → Type} (shown : ∀ g, Option (α g)) (f : ∀ g, α g → ℕ) {o s b : ℕ} (some : 0 < b) (none : b + 2 ≤ s) (k : ∀ g, ∀ t ∈ shown g, b ≤ o * s / max o (f g t) - 2) :
    ∃ p, (o ≤ p ∧ ∀ g, ∀ t ∈ shown g, f g t ≤ p) ∧ p * (b + 2) ≤ o * s := by
  have one g : max o ((shown g).elim 0 (f g)) * (b + 2) ≤ o * s := by
    cases e : shown g with
    | none => simpa using Nat.mul_le_mul_left o none
    | some t => exact (Nat.mul_le_mul_left _ (show b + 2 ≤ o * s / max o (f g t) by have := k g t e; omega)).trans (Nat.mul_div_le ..)
  refine ⟨max (max o ((shown false).elim 0 (f false))) (max o ((shown true).elim 0 (f true))), ⟨by omega, fun g t e => ?_⟩, by rw [max_mul]; exact max_le (one _) (one _)⟩
  cases g <;> simp [Option.mem_def.1 e]
theorem Proof.twoMore {o s b p : ℕ} (some : 0 < b) (k : b ≤ o * s / max o p - 2) : b + 2 ≤ s := by
  have : o * s / max o p ≤ s := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (le_max_left ..)); omega
/-- **A setup**: within the printed limits, with different first bytes, a copy has room. -/
theorem printedRoom {setup} (provider : Provider setup) (shown : ∀ guard, Option (Tied provider guard)) {batches} (some : 0 < batches) (any : ∃ guard, (shown guard).isSome)
    (apart : ∀ a ∈ shown true, ∀ b ∈ shown false, a.root.papers.describe ≠ b.root.papers.describe) (few : ∀ guard, ∀ t ∈ shown guard, batches ≤ batchesBeside guard setup.schedules provider.plans t.root) :
    provider.HasRoom shown batches := ⟨apart, Proof.places shown (fun _ t => t.places) some (let ⟨g, e⟩ := any; Proof.twoMore some (few g _ (Option.get_mem e))) few⟩
/-- **Rooms**: the same, with the limits printed on room 0. -/
theorem Rooms.printedRoom {shared} {rooms : Rooms shared} (staff : rooms.Staff) (shown : ∀ guard, Option (rooms.Tied (staff.plans 0) guard)) {budget : VerifiableInference.LinkBudget} (some : 0 < budget.batches) (any : ∃ guard, (shown guard).isSome)
    (apart : ∀ a ∈ shown true, ∀ b ∈ shown false, a.root.papers.describe ≠ b.root.papers.describe) (few : ∀ guard, ∀ t ∈ shown guard, budget.batches ≤ batchesBeside guard (rooms.files 0).schedules (staff.plans 0) t.root) :
    staff.Leaves shown budget := ⟨apart, Final.Proof.places shown (fun g t => Scrolls.opens (t.root.on (rooms.files 0).schedules g).pair) some (let ⟨g, e⟩ := any; Final.Proof.twoMore some (few g _ (Option.get_mem e))) few⟩
end KL.Final
