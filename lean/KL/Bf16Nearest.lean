-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Nearest.lean: nearest gives a finite bf16 number, and none is nearer. -/
import KL.Bf16Store
namespace KL.Bf16
/-- Eight bits times a power of two. -/
def Finite (y : ℚ) : Prop := ∃ m z : ℤ, |m| ≤ 255 ∧ -133 ≤ z ∧ z ≤ 120 ∧ y = m * 2 ^ z
theorem Finite.abs {y} (h : Finite y) : |y| ≤ largest := by
  obtain ⟨m, z, a, -, c, rfl⟩ := h
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ z)]
  exact mul_le_mul (by exact_mod_cast a) ((zpow_le_zpow_right₀ one_le_two c).trans_eq (zpow_natCast 2 120)) (by positivity) (by norm_num)
theorem nearest_within {x : ℚ} (top : |x| ≤ largest) : Finite (nearest x) ∧ ∀ y, Finite y → |x - nearest x| ≤ |x - y| := by
  obtain ⟨z, lo, hi, a, c⟩ : ∃ z : ℤ, -133 ≤ z ∧ z ≤ 120 ∧ (z = -133 ∨ 2 ^ (z + 7) ≤ |x|) ∧ |x| ≤ 2 ^ (z + 8) := by
    by_cases h : |x| ≤ 2 ^ (-133 + 8 : ℤ); · exact ⟨_, le_rfl, by omega, .inl rfl, h⟩
    have pos : 0 < |x| := lt_trans (by positivity) (not_le.1 h)
    have u := (Int.zpow_le_iff_le_log (R := ℚ) one_lt_two pos).1 (by exact_mod_cast (not_le.1 h).le)
    have v := (Int.lt_zpow_iff_log_lt (R := ℚ) (x := 128) one_lt_two pos).1 (top.trans_lt (by norm_num [largest]))
    refine ⟨Int.log 2 |x| - 7, by omega, by omega, .inr ?_, ?_⟩
    · rw [sub_add_cancel]; exact_mod_cast Int.zpow_log_le_self (R := ℚ) one_lt_two pos
    · rw [show Int.log 2 |x| - 7 + 8 = Int.log 2 |x| + 1 by ring]; exact_mod_cast (Int.lt_zpow_succ_log_self (R := ℚ) one_lt_two |x|).le
  have p : (0 : ℚ) < 2 ^ z := by positivity
  obtain ⟨t, rfl⟩ : ∃ t, x = t * 2 ^ z := ⟨x / 2 ^ z, by field_simp⟩
  rw [nearest_at lo a c top, mul_div_cancel_right₀ _ p.ne', ← round_eq]
  simp only [abs_mul, abs_of_pos p, add_comm z, zpow_add₀ (two_ne_zero' ℚ), mul_le_mul_iff_of_pos_right p] at a c top
  have near := abs_le.1 (abs_sub_round t)
  have most (n : ℤ) (h : |t| ≤ n) : |round t| ≤ n := by
    rw [abs_le] at h ⊢
    have : (-n - 1 : ℚ) < round t ∧ (round t : ℚ) < n + 1 := by constructor <;> linarith [h.1, h.2, near.1, near.2]
    norm_cast at this; omega
  constructor
  · by_cases k : |round t| ≤ 255; · exact ⟨_, z, k, lo, hi, rfl⟩
    have := most 256 (by norm_num at c ⊢; exact c)
    refine ⟨round t / 2, z + 1, by rw [abs_le] at *; omega, by omega, lt_of_le_of_ne hi fun e => k (most 255 ?_), ?_⟩
    · subst e; exact le_of_mul_le_mul_right (top.trans_eq (by norm_num [largest])) p
    · rw [zpow_add_one₀ two_ne_zero, show (round t : ℚ) = (round t / 2 * 2 : ℤ) by congr 1; rw [abs_le] at *; omega]; push_cast; ring
  rintro _ ⟨m, k, hm, lo', -, rfl⟩
  rw [show k = k - z + z by ring, zpow_add₀ two_ne_zero, ← mul_assoc, ← sub_mul, ← sub_mul, abs_mul, abs_mul, mul_le_mul_iff_of_pos_right (abs_pos.2 p.ne')]
  rcases le_or_gt z k with g | g
  · obtain ⟨n, e⟩ := Int.le.dest g
    simpa [show k - z = n by omega] using round_le t (m * 2 ^ n)
  · have : |m * (2 : ℚ) ^ (k - z)| ≤ 255 * 2 ^ (-1 : ℤ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (k - z))]
      exact mul_le_mul (by exact_mod_cast hm) (zpow_le_zpow_right₀ one_le_two (by omega)) (by positivity) (by norm_num)
    have b := a.resolve_left (by omega); have := abs_sub_abs_le_abs_sub t (m * 2 ^ (k - z))
    norm_num at *; linarith [abs_sub_round t]
theorem nearest_is (x : ℚ) : Finite (nearest x) ∧ ∀ y, Finite y → |x - nearest x| ≤ |x - y| := by
  by_cases h : |x| ≤ largest; · exact nearest_within h
  rcases lt_abs.1 (not_le.1 h) with k | k
  · rw [nearest_top k.le]
    exact ⟨⟨255, 120, by norm_num [largest]⟩, fun y m => by have := abs_le.1 m.abs; rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith⟩
  · rw [nearest_bottom (by linarith)]
    exact ⟨⟨-255, 120, by norm_num [largest]⟩, fun y m => by have := abs_le.1 m.abs; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith⟩
end KL.Bf16
