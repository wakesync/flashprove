-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BondCircle.lean: the check that several plans stand under common roots. Each plan and each bond gives a line, and the check compares the lines. -/
import KL.Klp
import KL.BondKlv
namespace KL.Bond
open KL.Klv KL.Bridge KL.Parse
/-- A plan's line. -/
structure Seat where
  (pin describe : List UInt8)
  (opens serves : ℕ)
deriving DecidableEq
/-- A bond's line, with its plan's pin and all of the root's texts. -/
structure Strap where
  (plan describe : List UInt8)
  guard : Bool
  told : Half × List (ℕ × Option Run.MatKind × Option Run.MatKind)
  (places serves : ℕ)
deriving DecidableEq
text_of Seat Strap
def seatOf (pin : List UInt8) (T : Papers) (X : Scrolls) : Seat := ⟨pin, T.describe, Scrolls.opens T.pair, X.serves T.pair⟩
def strapOf (pin : List UInt8) (guard : Bool) (T : Papers) (R : Root) (both : Scrolls) : Strap := let S := R.on T guard
  ⟨pin, R.papers.describe, guard, (R.half guard, drawnKinds S.kinds (Bridge.movesOf (R.half guard))), Scrolls.opens S.pair, both.serves S.pair⟩
/-- A bond with the numbers of its member and its root. -/
abbrev Placed := ℕ × ℕ × Strap
variable (members rooms : List Seat) (bonds : List Placed)
def placesOf (p : Placed → Bool) : ℕ := (bonds.map fun b => if p b then b.2.2.places else 0).sum
def widest (i : ℕ) (x : Seat) : ℕ := let on g := placesOf bonds fun b => b.1 = i ∧ b.2.2.guard = g; max x.opens (max (on false) (on true))
/-- **The printed limit**: batches a copy of member i. -/
def batchesOf (i : ℕ) (x : Seat) : ℕ := x.opens * x.serves / widest bonds i x - 1
/-- **klo circle**: bonds on one root have its texts and room on it, none begins as a batch does, and each member has room. -/
def circle : Bool := (members.length ≤ 16 ∧ bonds.length ≤ 32) ∧ (∀ x ∈ members.zipIdx, 0 < batchesOf bonds x.2 x.1) ∧ ∀ b ∈ bonds, members[b.1]?.map (·.pin) = some b.2.2.plan ∧
  (∀ x ∈ members ++ rooms, ¬ b.2.2.describe <+: x.describe ∧ ¬ x.describe <+: b.2.2.describe) ∧ placesOf bonds (·.2.1 = b.2.1) ≤ b.2.2.places * b.2.2.serves ∧ ∀ a ∈ bonds, a.2.1 = b.2.1 → b.2.2.guard = a.2.2.guard ∧ b.2.2.told = a.2.2.told
variable {rooms} {n m k : ℕ} {seat : Fin n → Seat} {strap : Fin k → Strap} {memberOf : Fin k → Fin n} {rootOf : Fin k → Fin m}
theorem circle_gives : let bonds : List Placed := List.ofFn fun e => (memberOf e, rootOf e, strap e); circle (List.ofFn seat) rooms bonds → (n ≤ 16 ∧ k ≤ 32) ∧
    (∀ i, ∀ batches ≤ batchesOf bonds i.1 (seat i), ∃ places, ((seat i).opens ≤ places ∧ ∀ g, ∑ e with memberOf e = i ∧ (strap e).guard = g, (strap e).places ≤ places) ∧ places * (batches + 1) ≤ (seat i).opens * (seat i).serves) ∧
    ∀ e, (∀ x, (∃ i, seat i = x) ∨ x ∈ rooms → ¬ (strap e).describe <+: x.describe ∧ ¬ x.describe <+: (strap e).describe) ∧ ∑ a with rootOf a = rootOf e, (strap a).places ≤ (strap e).places * (strap e).serves ∧
      ∀ a, rootOf a = rootOf e → (strap e).guard = (strap a).guard ∧ (strap e).told = (strap a).told := by
  intro bonds yes
  obtain ⟨few, room, each⟩ := of_decide_eq_true yes
  have sum p : placesOf bonds p = ∑ e with p (memberOf e, rootOf e, strap e), (strap e).places := by rw [placesOf, List.map_ofFn, List.sum_ofFn, Finset.sum_filter]; rfl
  refine ⟨by simpa [bonds] using few, fun i b le => ⟨widest bonds i (seat i), ⟨le_max_left .., fun g => ?_⟩, ?_⟩, fun e => ?_⟩
  · simp only [widest, sum, decide_eq_true_eq, Fin.val_inj]; cases g <;> omega
  · have := room (seat i, i) (List.mem_zipIdx_iff_getElem?.2 (by simp))
    exact (Nat.mul_le_mul_left _ (show _ ≤ _ / widest bonds i (seat i) by unfold batchesOf at *; dsimp only at this; omega)).trans (Nat.mul_div_le ..)
  obtain ⟨-, a, b, c⟩ := each _ (List.mem_ofFn.2 ⟨e, rfl⟩)
  exact ⟨fun x u => a x (List.mem_append.2 (u.imp_left List.mem_ofFn.2)), by simpa only [sum, decide_eq_true_eq, Fin.val_inj] using b, fun x u => c _ (List.mem_ofFn.2 ⟨x, rfl⟩) (congrArg Fin.val u)⟩
end KL.Bond
