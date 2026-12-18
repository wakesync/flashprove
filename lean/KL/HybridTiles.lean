-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridTiles.lean: sums over the triangle of tiles, where a request may fill its slot. After SuperTiles. -/
import KL.HybridSite
import KL.SuperTiles
namespace KL.Super.Hybrid
open Finset Function Spec Nemotron Nemotron.Axis
variable [Reach] {B : Batch} {W : World} {e : Env} {L : Starts} {t : ℕ}
/-- One whole triangle. -/
def Seated (B : Batch) : Prop := B.tiled ∧ B.spans ≤ Reach.spans
theorem Seated.broad (h : Seated B) : B.broad := h.1.broad
theorem Seated.least (h : Seated B) {s} (hs : s < B.spans) : Spec.least s = 0 := if_pos (hs.trans_le h.2)
theorem Seated.bits (h : Seated B) : (32 * B.spans : ℤ) ≤ 2 ^ (10 + more B) ∧ (2 : ℤ) ^ (32 + more B) = 2 ^ 22 * 2 ^ (10 + more B) ∧ more B ≤ 3 ∧ B.spans ≤ 256 := by
  have := h.2; rcases Reach.is with ⟨-, p, -⟩ | ⟨-, p, -⟩ <;> rcases more_is (B := B) with q | q | q <;> rw [q.1] <;> omega
theorem span_lt (hB : Seated B) (he : Ok e) : e B.span < B.spans ∧ e B.span < 256 := by have := (AttentionRules.span_lt hB.1 he).1; have := hB.bits; omega
variable [Fold] [Folds B]
theorem tile_to (hB : Seated B) {s k} (hs : s < B.spans) (hk : k ≤ Fold.most s) : tileRow (tileAt s k) = s ∧ tileColumn (tileAt s k) = k ∧ tileAt s k ≤ (tile B).top :=
  Spec.tile_to hB.1 hs hk (hB.least hs ▸ k.zero_le)
theorem tile_from (hB : Seated B) {j} (h : j ≤ (tile B).top) : tileRow j < B.spans ∧ j = tileAt (tileRow j) (tileColumn j) ∧ tileColumn j ≤ Fold.most (tileRow j) ∧ tileColumn j < B.spans :=
  have k := Spec.tile_from hB.1 h; ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.2⟩
theorem sum_row (hB : Seated B) {s : ℕ} (hs : s < B.spans) (f : ℕ → ℤ) : ∑ j ∈ range ((tile B).top + 1), (if s = tileRow j then f j else 0) = ∑ k ∈ range (Fold.most s + 1), f (tileAt s k) := by
  simpa only [hB.least hs, Nat.zero_le, if_true] using sum_line hB.1 hs f
variable (hB : Seated B) (based : Based (tileData B) W) (he : Ok e)
include hB based he
theorem at_tile {L} (hL : Lays B L W) {k} (ht : e (tile B) = tileAt (e B.span) k) (hk : k ≤ Fold.most (e B.span)) (y z : Ex) :
    (Ex.sums [B.span, keyspan B, c] (triangle B * y * z)).val W e = ∑ j ∈ range 128, (y * z).val W (update (update e (keyspan B) k) c j) ∧
    (Ex.sum B.span (inRow B * y)).val W e = y.val W e ∧
    (later B).val W e = if B.start L (e B.card) (e B.slot) (row B e) ≤ 32 * k + e key ∧ 32 * k + e key ≤ row B e then 0 else 1 :=
  AttentionRules.at_tile hB.1 based he hL ht hk (hB.least (span_lt hB he).1 ▸ k.zero_le) y z
theorem in_row (y : Ex) : (Ex.sums [tile B, key] (inRow B * y)).val W e =
    ∑ k ∈ range (Fold.most (e B.span) + 1), ∑ j ∈ range 32, y.val W (update (update e (tile B) (tileAt (e B.span) k)) key j) := by
  rw [← sum_row hB (span_lt hB he).1 fun u => ∑ j ∈ range 32, y.val W (update (update e (tile B) u) key j)]
  refine sum_congr rfl fun u hu => ?_
  simp only [Ex.sums, List.foldr, Ex.val_sum, Ex.val_mul]
  rw [sum_congr rfl fun j hj => by rw [Spec.val_inRow based (ok_at (ok_at he hu) hj)]]
  split_ifs with h <;> simp [h]
theorem in_triangle {z : Ex} (y : Env → ℤ) (hz : ∀ e, z.val W e = (triangle B).val W e * y e) : (Ex.sums [tile B, keyspan B, key] z).val W e =
    ∑ k ∈ range (Fold.most (e B.span) + 1), ∑ j ∈ range 32, y (update (update (update e (tile B) (tileAt (e B.span) k)) (keyspan B) k) key j) := by
  have s := span_lt hB he
  have := sum_row hB s.1 fun u => ∑ j ∈ range 32, y (update (update (update e (tile B) u) (keyspan B) (tileColumn u)) key j)
  refine (sum_congr rfl fun u hu => ?_).trans (this.trans (sum_congr rfl fun k hk => by rw [(tile_to hB s.1 (by simpa [Nat.lt_succ_iff] using hk)).2.1]))
  simp only [Ex.sums, List.foldr, Ex.val_sum, hz]
  rw [sum_congr rfl fun v hv => sum_congr rfl fun j hj => by rw [Spec.val_triangle based (ok_at (ok_at (ok_at he hu) hv) hj) hB.1]]
  have := tile_from hB (Nat.le_of_lt_succ (mem_range.1 hu))
  split_ifs with h <;> simp [h]
  omega
end KL.Super.Hybrid
