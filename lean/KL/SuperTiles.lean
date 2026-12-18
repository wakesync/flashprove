-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperTiles.lean: sums over Super's triangle of tiles. After KL/SpecTiles and KL/NemScores. -/
import KL.SuperSite
import KL.NemScores
namespace KL.Super
open Finset Function Spec Nemotron Nemotron.Axis
open Nemotron.AttentionRules (span_lt)
variable {B : Batch} {W : World} {e : Env} {L : Starts} {t : ℕ}
variable [F : Fold]
variable [Z : Folds B]
theorem keys_from {s p o τ : ℕ} (hp : p < 32) (ht : 32 * s + p = t) (hτ : t = o + τ) (g : ℕ → ℕ → ℤ) (f : ℕ → ℤ)
    (h : ∀ k ≤ Fold.most s, ∀ j < 32, g k j = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then f (32 * k + j - o) else 0) : ∑ k ∈ range (Fold.most s + 1), ∑ j ∈ range 32, g k j = ∑ r ∈ range (τ + 1), f r := by
  have := Fold.le_most s
  rw [← sum_subset (range_subset_range.2 (Nat.succ_le_succ this.1)) fun k a b => sum_eq_zero fun j d => by rw [mem_range] at a b d; rw [h k (by omega) j d, if_neg (by omega)],
    sum_keys hp _ (fun r => if o ≤ r then f (r - o) else 0) fun k m j m' => by rw [h k (by omega) j m']; split_ifs <;> omega, ht, sum_from (by omega), show t - o = τ by omega]
end KL.Super
