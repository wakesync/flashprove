-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CurveFall.lean: bounds on exp and the sigmoid in integers (from KL/SaysCurveSoft). -/
import KL.SaysCurve
set_option compiler.extract_closed false
namespace KL.Fall
/-! ## Bounds on exp (-x / n), in units of 2^-30 -/
def fall (b : ℕ × ℕ) : ℕ × ℕ := (b.1 * 1069555701 / 2 ^ 30, b.2 * 1069555702 / 2 ^ 30 + 1)
def falls : Array (ℕ × ℕ) := (List.iterate fall (2 ^ 30, 2 ^ 30) 6145).toArray
theorem fall_is (k : ℕ) : (fall^[k] (2 ^ 30, 2 ^ 30)).1 ≤ 2 ^ 30 * Real.exp (-k / 256) ∧ 2 ^ 30 * Real.exp (-k / 256) ≤ (fall^[k] (2 ^ 30, 2 ^ 30)).2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have b := abs_le.1 (Real.exp_bound (x := -1 / 256) (by rw [abs_le]; constructor <;> norm_num) (n := 5) (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, show |(-1 / 256 : ℝ)| = 1 / 256 by rw [neg_div, abs_neg, abs_of_pos]; norm_num] at b
    have b1 : 1069555701 / 2 ^ 30 ≤ Real.exp (-1 / 256) := by norm_num at b ⊢; linarith
    have b2 : Real.exp (-1 / 256) ≤ 1069555702 / 2 ^ 30 := by norm_num at b ⊢; linarith
    rw [Function.iterate_succ_apply', show -((k + 1 : ℕ) : ℝ) / 256 = -k / 256 + -1 / 256 by push_cast; ring, Real.exp_add, ← mul_assoc]
    generalize fall^[k] _ = y at ih ⊢
    have f := Nat.lt_floor_add_one (((y.2 * 1069555702 : ℕ) : ℝ) / (2 ^ 30 : ℕ)); rw [Nat.floor_div_eq_div, ← Nat.cast_add_one] at f
    refine ⟨Nat.cast_div_le.trans ?_, le_trans ?_ f.le⟩ <;> rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, mul_div_assoc]
    exacts [mul_le_mul ih.1 b1 (by norm_num) (by positivity), mul_le_mul ih.2 b2 (by positivity) (by positivity)]
theorem falls_at (k : ℕ) (d) : falls.getD k d = if k < 6145 then fall^[k] (2 ^ 30, 2 ^ 30) else d := by
  unfold falls; generalize 6145 = N; split_ifs with h <;> simp [Array.getD, h]
def under (n x : ℕ) : ℕ := (falls.getD (256 * x / n + 1) (0, 0)).1
def above (n x : ℕ) : ℕ := (falls.getD (min 6144 (256 * x / n)) (0, 0)).2
theorem under_le {n x : ℕ} {t : ℝ} (h : t ≤ x / n) : under n x ≤ 2 ^ 30 * Real.exp (-t) := by
  rw [under, falls_at]; split_ifs
  · refine (fall_is _).1.trans ?_
    have := Nat.lt_floor_add_one (((256 * x : ℕ) : ℝ) / n); rw [Nat.floor_div_eq_div] at this
    gcongr; push_cast at this ⊢; rw [mul_div_assoc] at this; linarith
  · simp only [Nat.cast_zero]; positivity
theorem le_above {n x : ℕ} {t : ℝ} (h : x / n ≤ t) : 2 ^ 30 * Real.exp (-t) ≤ above n x := by
  rw [above, falls_at, if_pos (by omega)]; refine le_trans ?_ (fall_is _).2
  have := Nat.cast_div_le (α := ℝ) (m := 256 * x) (n := n); have m := min_le_right (6144 : ℝ) (256 * x / n : ℕ)
  gcongr; push_cast at this ⊢; rw [mul_div_assoc] at this; linarith
attribute [irreducible] under above

/-! ## The sigmoid, in units of 2^-30 -/
def ratio (e : ℕ) : ℤ := (2 ^ 60 / (2 ^ 30 + e) : ℕ)
def sigmoidLow (n : ℕ) (x : ℤ) : ℤ := if 0 ≤ x then ratio (above n x.natAbs) else 2 ^ 30 - ratio (under n x.natAbs) - 1
def sigmoidHigh (n : ℕ) (x : ℤ) : ℤ := 2 ^ 30 - sigmoidLow n (-x)
theorem turned (t : ℝ) : 1 / (1 + Real.exp (-t)) = 1 - 1 / (1 + Real.exp (- -t)) := by rw [neg_neg, Real.exp_neg]; have := Real.exp_pos t; field_simp; ring
theorem low_le {n : ℕ} {x : ℤ} {t : ℝ} (h : x / n ≤ t) : sigmoidLow n x ≤ 2 ^ 30 * (1 / (1 + Real.exp (-t))) := by
  have e (y : ℝ) (p : 0 < y) : 2 ^ 30 * (1 / (1 + y)) = (2 ^ 60 : ℕ) / (2 ^ 30 + 2 ^ 30 * y) := by push_cast; field_simp; norm_num
  unfold sigmoidLow ratio; split_ifs with p
  · have := le_above (n := n) (x := x.natAbs) (t := t) (by rwa [Nat.cast_natAbs, abs_of_nonneg p])
    rw [e _ (Real.exp_pos _), Int.cast_natCast]; refine Nat.cast_div_le.trans ?_; gcongr; push_cast; linarith
  · have := under_le (n := n) (x := x.natAbs) (t := -t) (by rw [Nat.cast_natAbs, abs_of_neg (not_le.1 p)]; push_cast; rw [neg_div]; linarith)
    have f := Nat.lt_floor_add_one (((2 ^ 60 : ℕ) : ℝ) / (2 ^ 30 + under n x.natAbs : ℕ)); rw [Nat.floor_div_eq_div] at f
    have g : (2 ^ 60 : ℕ) / (2 ^ 30 + 2 ^ 30 * Real.exp (- -t)) ≤ ((2 ^ 60 : ℕ) : ℝ) / (2 ^ 30 + under n x.natAbs : ℕ) := by gcongr; push_cast; linarith
    rw [turned, mul_sub, e _ (Real.exp_pos _), Int.cast_sub, Int.cast_sub, Int.cast_natCast]; simp only [Int.cast_pow, Int.cast_ofNat, Int.cast_one]; linarith
theorem le_high {n : ℕ} {x : ℤ} {t : ℝ} (h : t ≤ x / n) : 2 ^ 30 * (1 / (1 + Real.exp (-t))) ≤ sigmoidHigh n x := by
  have := low_le (n := n) (x := -x) (t := -t) (by push_cast; rw [neg_div]; linarith)
  rw [turned, sigmoidHigh]; push_cast; linarith
end KL.Fall
