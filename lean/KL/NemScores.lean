-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemScores.lean: lemmas on spans and tiles. -/
import KL.NemKit
namespace KL.Nemotron.AttentionRules
open Finset Function Spec Axis
variable {W : World} {B : Batch} {i : ℕ} {e : Env} {x : Ex} {b : ℕ → ℤ} {A : ℤ}

variable [Reach] (hB : B.tiled) (based : Based (tileData B) W) (he : Ok e)
include hB he
theorem span_lt : e B.span < B.spans ∧ e B.span < max 64 Reach.spans := by have := he B.span; have := hB.sizes; simp only [span_top] at *; omega
omit he in
theorem at_tile [Fold] [Folds B] (based : Based (tileData B) W) (he : Ok e) {L} (hL : Lays B L W) {k} (ht : e (tile B) = tileAt (e B.span) k) (hk : k ≤ Fold.most (e B.span)) (hl : least (e B.span) ≤ k) (y z : Ex) :
    (Ex.sums [B.span, keyspan B, c] (triangle B * y * z)).val W e = ∑ j ∈ range 128, (y * z).val W (update (update e (keyspan B) k) c j) ∧
    (Ex.sum B.span (inRow B * y)).val W e = y.val W e ∧ 
    (later B).val W e = if B.start L (e B.card) (e B.slot) (row B e) ≤ 32 * k + e key ∧ 32 * k + e key ≤ row B e then 0 else 1 := by
  have s := span_lt hB he; have t := tile_to hB s.1 hk hl; have := most_lt s.1 hk
  have m : e B.span ∈ range (B.span.top + 1) := mem_range.2 (Nat.lt_succ_of_le (he _))
  have m' : k ∈ range ((keyspan B).top + 1) := by simp; omega
  simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_eq_single_of_mem _ m fun u hu ne => sum_eq_zero fun v hv => sum_eq_zero fun j hj => by simp [val_triangle based (ok_at (ok_at (ok_at he hu) hv) hj), ht, t.1, ne], update_eq_self,
      sum_eq_single_of_mem _ m' fun v hv ne => sum_eq_zero fun j hj => by simp [val_triangle based (ok_at (ok_at he hv) hj), ht, t.2.1, ne]]
    exact sum_congr rfl fun j hj => by simp [val_triangle based (ok_at (v := c) (ok_at he m') hj), ht, t.1, t.2.1]
  · rw [sum_eq_single_of_mem _ m fun u hu ne => by simp [val_inRow based (ok_at he hu), ht, t.1, ne], update_eq_self, val_inRow based he, ht, t.1]; simp
  · have : e key ≤ 31 := he key
    have : e pos ≤ 31 := he pos
    rw [val_unseen hB hL he based, ht, t.1, t.2.1, Batch.start, show row B e / 32 = e B.span by unfold row; omega, row]; omega
end KL.Nemotron.AttentionRules
