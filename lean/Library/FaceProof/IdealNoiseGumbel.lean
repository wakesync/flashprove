-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseGumbel.lean: the tail of a Gumbel variable at a temperature, moved up as gumbelValue is. Lowering the threshold by d multiplies it by at most e^(d / T).
-/
import Face.Gumbel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace FlashProve.IdealNoise
open Real

/-- The probability that T · gumbelValue u is at least z, for a uniform u in (0, 1). -/
noncomputable def idealTail (T z : ℝ) : ℝ := 1 - exp (-(32 * exp (-(z / T))))

theorem le_gumbel_iff {T U z : ℝ} (hT : 0 < T) (U0 : 0 < U) (U1 : U < 1) : z ≤ T * gumbelValue U ↔ U ≤ idealTail T z := by
  have h1 : 0 < 1 - U := by linarith
  have hlog : 0 < -log (1 - U) := by
    have := Real.log_neg h1 (by linarith)
    linarith
  have l32 : 5 * log 2 = log 32 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have e32 : exp (5 * log 2 - z / T) = 32 * exp (-(z / T)) := by
    rw [sub_eq_add_neg, exp_add, l32, exp_log (by norm_num)]
  unfold gumbelValue idealTail
  rw [← div_le_iff₀' hT]
  constructor
  · intro h
    have a : log (-log (1 - U)) ≤ 5 * log 2 - z / T := by linarith
    have b := (log_le_iff_le_exp hlog).1 a
    rw [e32] at b
    have c : -(32 * exp (-(z / T))) ≤ log (1 - U) := by linarith
    have d := (le_log_iff_exp_le h1).1 c
    linarith
  · intro h
    have d : exp (-(32 * exp (-(z / T)))) ≤ 1 - U := by linarith
    have c := (le_log_iff_exp_le h1).2 d
    have b : -log (1 - U) ≤ exp (5 * log 2 - z / T) := by rw [e32]; linarith
    have a := (log_le_iff_le_exp hlog).2 b
    linarith

theorem one_sub_exp_le {a : ℝ} (v : ℝ) (ha : 1 ≤ a) : 1 - exp (-(a * v)) ≤ a * (1 - exp (-v)) := by
  have h := one_add_mul_self_le_rpow_one_add (s := exp (-v) - 1) (by linarith [exp_pos (-v)]) ha
  have e : (1 + (exp (-v) - 1)) ^ a = exp (-(a * v)) := by
    rw [add_sub_cancel, ← exp_mul]; congr 1; ring
  rw [e] at h
  linarith

theorem idealTail_shift {T d : ℝ} (z : ℝ) (hT : 0 < T) (hd : 0 ≤ d) : idealTail T (z - d) ≤ exp (d / T) * idealTail T z := by
  unfold idealTail
  have : 32 * exp (-((z - d) / T)) = exp (d / T) * (32 * exp (-(z / T))) := by
    rw [show -((z - d) / T) = d / T + -(z / T) by ring, exp_add]; ring
  rw [this]
  exact one_sub_exp_le _ (one_le_exp (by positivity))

theorem idealTail_pos (T z : ℝ) : 0 < idealTail T z := by
  unfold idealTail
  have : exp (-(32 * exp (-(z / T)))) < 1 := Real.exp_lt_one_iff.2 (by have := exp_pos (-(z / T)); linarith)
  linarith

theorem idealTail_lt_one (T z : ℝ) : idealTail T z < 1 := by
  unfold idealTail
  linarith [exp_pos (-(32 * exp (-(z / T))))]

theorem exp_three_halves : exp (3 / 2) ≤ 32 / 7 := by
  have e3 : exp (3 / 2) ^ 2 = exp 1 ^ 3 := by
    rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
  have lt : exp 1 ^ 3 < 2.7182818286 ^ 3 := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
  refine (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (two_ne_zero)).1 ?_
  rw [e3]
  exact lt.le.trans (by norm_num)

theorem exp_neg_seven : exp (-7) ≤ 1 / 1090 := by
  have e7 : exp 7 = exp 1 ^ 7 := by
    rw [← exp_nat_mul]; norm_num
  have lt : (2.7182818283 : ℝ) ^ 7 < exp 1 ^ 7 := pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by norm_num)
  have big : (1090 : ℝ) ≤ exp 7 := by
    rw [e7]; exact le_trans (by norm_num) lt.le
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) big

/-- Below 1.5 T the tail is nearly 1. -/
theorem idealTail_low {T z : ℝ} (hT : 0 < T) (hz : z ≤ T * (3 / 2)) : 1 - 1 / 1090 ≤ idealTail T z := by
  unfold idealTail
  have a : z / T ≤ 3 / 2 := by rw [div_le_iff₀' hT]; exact hz
  have b : exp (-(3 / 2)) ≤ exp (-(z / T)) := exp_le_exp.2 (by linarith)
  have c : (7 : ℝ) / 32 ≤ exp (-(3 / 2)) := by
    rw [exp_neg, show (7 : ℝ) / 32 = (32 / 7)⁻¹ by norm_num]
    exact inv_anti₀ (exp_pos _) exp_three_halves
  have d : exp (-(32 * exp (-(z / T)))) ≤ exp (-7) := exp_le_exp.2 (by linarith)
  linarith [exp_neg_seven]

/-- The constants of the table's errors. -/
theorem constant {b t : ℝ} (hb : 2 ^ 16 ≤ b) (ht : 1 ≤ t) :
    1 / (1 - 1 / 1090) * (1 / (1 - 1 / 2 ^ 12)) * exp (2 * (1 / 2 ^ 9 + 1 / b) + 512 / (t * b)) ≤ exp (1 / 192 + 1 / (128 * t)) := by
  have b0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have t0 : 0 < t := by linarith
  have i1 : 1 / b ≤ 1 / 2 ^ 16 := one_div_le_one_div_of_le (by norm_num) hb
  have i2 : 512 / (t * b) ≤ 1 / (128 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have split : exp (1 / 192 + 1 / (128 * t)) = exp (125 / 98304) * exp (1 / 256 + 1 / 2 ^ 15 + 1 / (128 * t)) := by
    rw [← exp_add]; congr 1; ring
  rw [split]
  have k : 1 / (1 - 1 / 1090) * (1 / (1 - 1 / 2 ^ 12)) ≤ exp (125 / 98304) :=
    le_trans (by norm_num) (add_one_le_exp (125 / 98304 : ℝ))
  exact mul_le_mul k (exp_le_exp.2 (by linarith)) (exp_pos _).le (exp_pos _).le

end FlashProve.IdealNoise
