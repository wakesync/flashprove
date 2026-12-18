-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarMath.lean: roundings, weights and the least reference of the far function. -/
import KL.FarF
namespace KL.Far
open Finset
variable {x : ℚ} {y r : ℤ} {keys : Finset ℕ} {s : ℕ → ℤ} {own : ℕ}

theorem near_sub (x : ℚ) : |(near x : ℚ) - x| ≤ 1 / 2 := by
  have := Int.floor_le (x + 1 / 2); have := Int.lt_floor_add_one (x + 1 / 2); have := Int.floor_le (-x + 1 / 2); have := Int.lt_floor_add_one (-x + 1 / 2)
  unfold near; split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
theorem near_neg (x : ℚ) : near (-x) = -near x := by
  unfold near; rcases lt_trichotomy x 0 with h | rfl | h
  · rw [if_pos (by linarith), if_neg h.not_ge, neg_neg]
  · norm_num
  · rw [if_neg (by linarith), if_pos h.le, neg_neg]
theorem near_small (h : |x| < 1 / 2) : near x = 0 := by
  rw [abs_lt] at h; unfold near; split_ifs
  exacts [Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩, neg_eq_zero.2 (Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩)]
theorem near_int (n : ℤ) : near n = n := by
  have := abs_le.1 (near_sub n); have a : (near n : ℚ) < n + 1 := by linarith
  have b : (n : ℚ) < near n + 1 := by linarith
  norm_cast at a b; omega
theorem near_sign {σ : ℤ} (h : σ = 0 ∨ σ = 1 ∨ σ = -1) (x : ℚ) : near (σ * x) = σ * near x := by
  rcases h with rfl | rfl | rfl <;> simp [near_neg]; simpa using near_int 0
theorem near_scale (n : ℕ) (x : ℚ) : |near (2 * n * x) - 2 * n * near x| ≤ n := by
  have a := abs_le.1 (near_sub (2 * n * x)); have b := abs_le.1 (near_sub x); have : (0 : ℚ) ≤ n := n.cast_nonneg
  have u : ((near (2 * n * x) - 2 * n * near x : ℤ) : ℚ) < n + 1 := by push_cast; nlinarith
  have v : -(n + 1 : ℚ) < (near (2 * n * x) - 2 * n * near x : ℤ) := by push_cast; nlinarith
  generalize near (2 * n * x) - 2 * n * near x = z at *; norm_cast at u v; rw [abs_le]; omega
theorem near_sum (n : ℕ) (f : ℕ → ℚ) : |((∑ c ∈ range n, near (f c) : ℤ) : ℚ) - ∑ c ∈ range n, f c| ≤ n / 2 := by
  push_cast; rw [← sum_sub_distrib]; refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun c _ => near_sub _).trans_eq (by simp; ring))

theorem curve_in : ∀ i < 256, 2048 < curve.getD i 0 ∧ curve.getD i 0 < 4096 := by decide +kernel
theorem curve_at (y : ℤ) : (2048 : ℚ) < curve.getD (y % 256).toNat 0 ∧ (curve.getD (y % 256).toNat 0 : ℚ) < 4096 := by exact_mod_cast curve_in (y % 256).toNat (by omega)
theorem decay_nonneg (y : ℤ) : 0 ≤ decay y := by unfold decay; split_ifs <;> positivity
theorem one_lt_decay (h : y < 0) : 1 < decay y := by
  have : (2 : ℚ) ^ (-11 : ℤ) ≤ 2 ^ (-12 - y / 256) := zpow_le_zpow_right₀ one_le_two (by omega)
  rw [decay, if_pos (by omega)]; refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)); have := (curve_at y).1; norm_num [-List.getD_eq_getElem?_getD]; linarith
/-- What a reference of one less revives. -/
def again (y : ℤ) : ℚ := if 168 * 256 ≤ y ∧ y < 176 * 256 then curve.getD (y % 256).toNat 0 * 2 ^ (-4 - y / 256) else 0
theorem again_nonneg (y : ℤ) : 0 ≤ again y := by unfold again; split_ifs <;> positivity
theorem decay_sub (y : ℤ) : decay (y - 2048) = 256 * decay y + again y := by
  unfold decay again; rw [show (y - 2048) % 256 = y % 256 by omega, show -12 - (y - 2048) / 256 = -4 - y / 256 by omega]
  split_ifs <;> try omega
  · rw [show -4 - y / 256 = 8 + (-12 - y / 256) by ring, zpow_add₀ two_ne_zero]; ring
  all_goals simp
theorem cellOf_pred (r s : ℤ) : cellOf (r - 1) s = cellOf r s - 2048 := by unfold cellOf; omega
theorem mass_nonneg : 0 ≤ mass keys s r := sum_nonneg fun _ _ => decay_nonneg _
theorem mass_pred : mass keys s (r - 1) = 256 * mass keys s r + ∑ j ∈ keys, again (cellOf r (s j)) := by simp only [mass, cellOf_pred, decay_sub, sum_add_distrib, mul_sum]
theorem mass_le_pred : mass keys s r ≤ mass keys s (r - 1) := by
  have := mass_nonneg (keys := keys) (s := s) (r := r); have := sum_nonneg (s := keys) fun j _ => again_nonneg (cellOf r (s j)); rw [mass_pred]; linarith
theorem mass_anti : Antitone (mass keys s) := antitone_int_of_succ_le fun n => by simpa using mass_le_pred (r := n + 1)
theorem first_under {f : ℤ → ℚ} (anti : Antitone f) {top : ℤ} (dead : f (top + (21 : ℕ)) ≤ 1) (heavy : 1 < f (top - 1)) : IsLeast {r | f r ≤ 1} (top + (List.range 21).findIdx fun k : ℕ => f (top + k) ≤ 1) := by
  have hk := List.findIdx_le_length (p := fun k : ℕ => f (top + k) ≤ 1) (xs := List.range 21); rw [List.length_range] at hk
  refine ⟨?_, fun r hr => by_contra fun c => ?_⟩
  · rcases hk.eq_or_lt with q | q
    · rw [q]; exact dead
    · have := List.findIdx_getElem (p := fun k : ℕ => f (top + k) ≤ 1) (xs := List.range 21) (w := by simpa)
      rw [List.getElem_range] at this; exact of_decide_eq_true this
  · by_cases t : r < top; · exact (heavy.trans_le (anti (by omega))).not_ge hr
    obtain ⟨k, rfl⟩ := Int.le.dest (not_lt.1 t)
    have := List.not_of_lt_findIdx (p := fun k : ℕ => f (top + k) ≤ 1) (xs := List.range 21) (i := k) (by omega)
    simp at this; exact this.not_ge hr
theorem least_is (h : own ∈ keys) : IsLeast {r | mass keys s r ≤ 1} (least keys own s) := by
  have le (j) (hj : j ∈ keys) : s j ≤ keys.fold max (s own) s := (le_fold_max _).2 (.inr ⟨j, hj, le_rfl⟩)
  obtain ⟨j, hj, is⟩ : ∃ j ∈ keys, keys.fold max (s own) s ≤ s j := ((le_fold_max _).1 le_rfl).elim (⟨own, h, ·⟩) id
  refine first_under mass_anti ((sum_eq_zero fun j hj => if_neg (by have := le j hj; unfold cellOf; omega)).trans_le zero_le_one)
    ((one_lt_decay ?_).trans_le (single_le_sum (f := fun j => decay (cellOf _ (s j))) (fun _ _ => decay_nonneg _) hj))
  unfold cellOf; omega
theorem least_eq (h : own ∈ keys) (a : mass keys s r ≤ 1) (b : 1 < mass keys s (r - 1)) : least keys own s = r :=
  ((least_is h).2 a).antisymm (by_contra fun c => (b.trans_le (mass_anti (by omega))).not_ge (least_is (s := s) h).1)
end KL.Far
