-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseCertificate.lean: how a numeral bound on idealBound is checked. Exponentials are bounded by powers of rational numbers, and the last step compares natural numbers.
-/
import Face.IdealNoise
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace FlashProve.IdealNoise
open Real

theorem exp_le_inv_pow {y : ℝ} {m : ℕ} (pos : 0 < m) (below : y < m) : exp y ≤ ((1 - y / m) ^ m)⁻¹ := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast pos
  have part : 0 < 1 - y / m := by rw [sub_pos, div_lt_one m0]; exact below
  have one : exp (y / m) ≤ (1 - y / m)⁻¹ := by
    have h := add_one_le_exp (-(y / m))
    rw [← inv_inv (exp (y / m)), ← exp_neg]
    exact inv_anti₀ part (by linarith)
  calc exp y = exp (m * (y / m)) := by rw [mul_div_cancel₀ _ m0.ne']
    _ = exp (y / m) ^ m := exp_nat_mul _ _
    _ ≤ ((1 - y / m)⁻¹) ^ m := pow_le_pow_left₀ (exp_pos _).le one m
    _ = ((1 - y / m) ^ m)⁻¹ := inv_pow _ _

theorem exp_neg_le_inv_pow {y : ℝ} {m : ℕ} (pos : 0 < m) (nonneg : 0 ≤ y) : exp (-y) ≤ ((1 + y / m) ^ m)⁻¹ := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast pos
  have part : 0 < 1 + y / m := by positivity
  have one : exp (-(y / m)) ≤ (1 + y / m)⁻¹ := by
    have h := add_one_le_exp (y / m)
    rw [exp_neg]
    exact inv_anti₀ part (by linarith)
  calc exp (-y) = exp (m * (-(y / m))) := by rw [mul_neg, mul_div_cancel₀ _ m0.ne']
    _ = exp (-(y / m)) ^ m := exp_nat_mul _ _
    _ ≤ ((1 + y / m)⁻¹) ^ m := pow_le_pow_left₀ (exp_pos _).le one m
    _ = ((1 + y / m) ^ m)⁻¹ := inv_pow _ _

theorem two_pow_eq_exp (k : ℕ) : (2 : ℝ) ^ k = exp (k * log 2) := by
  rw [exp_nat_mul, exp_log (by norm_num)]

theorem exp_le_two_pow_mul {z y : ℝ} {k : ℕ} (h : z - k * 0.6931471803 ≤ y) : exp z ≤ 2 ^ k * exp y := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have b : z ≤ k * log 2 + y := by
    have := mul_le_mul_of_nonneg_left log_two_gt_d9.le k0
    linarith
  calc exp z ≤ exp (k * log 2 + y) := exp_le_exp.2 b
    _ = 2 ^ k * exp y := by rw [exp_add, two_pow_eq_exp]

theorem exp_neg_le_two_pow_mul {z y : ℝ} {k : ℕ} (h : y ≤ z - k * 0.6931471808) : exp (-z) ≤ (2 ^ k)⁻¹ * exp (-y) := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have b : -z ≤ -(k * log 2) + -y := by
    have := mul_le_mul_of_nonneg_left log_two_lt_d9.le k0
    linarith
  calc exp (-z) ≤ exp (-(k * log 2) + -y) := exp_le_exp.2 b
    _ = (2 ^ k)⁻¹ * exp (-y) := by rw [exp_add, exp_neg, two_pow_eq_exp]

theorem inv_le_div_of {W a b : ℝ} (W0 : 0 < W) (b0 : 0 < b) (h : b ≤ a * W) : W⁻¹ ≤ a / b := by
  rw [inv_eq_one_div, div_le_div_iff₀ W0 b0]
  linarith

/-- e^z ≤ 2^k · x / 2^20, checked at y = z - k · 0.6931471803. -/
theorem exp_le_of {z : ℝ} {k x : ℕ} (below : z - k * 0.6931471803 < 64)
    (enough : 2 ^ 20 ≤ x * (1 - (z - k * 0.6931471803) / 64) ^ 64) : exp z ≤ 2 ^ k * (x / 2 ^ 20) := by
  have part : 0 < 1 - (z - k * 0.6931471803) / 64 := by linarith
  have h := exp_le_inv_pow (y := z - k * 0.6931471803) (m := 64) (by norm_num) (by exact_mod_cast below)
  push_cast at h
  exact (exp_le_two_pow_mul le_rfl).trans
    (mul_le_mul_of_nonneg_left (h.trans (inv_le_div_of (pow_pos part 64) (by positivity) enough)) (by positivity))

/-- e^-z ≤ d / 2^70, checked at y = z - k · 0.6931471808. -/
theorem exp_neg_le_of {z : ℝ} {k d : ℕ} (nonneg : 0 ≤ z - k * 0.6931471808)
    (enough : 2 ^ 70 ≤ d * (2 ^ k * (1 + (z - k * 0.6931471808) / 64) ^ 64)) : exp (-z) ≤ d / 2 ^ 70 := by
  have part : 0 < 1 + (z - k * 0.6931471808) / 64 := by positivity
  have h := exp_neg_le_inv_pow (y := z - k * 0.6931471808) (m := 64) (by norm_num) nonneg
  push_cast at h
  refine (exp_neg_le_two_pow_mul le_rfl).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  rw [← mul_inv]
  exact inv_le_div_of (mul_pos (by positivity) (pow_pos part 64)) (by positivity) enough

/-- e^y ≤ e / 2^40 for a small y. -/
theorem exp_small_le_of {y : ℝ} {e : ℕ} (below : y < 16) (enough : 2 ^ 40 ≤ e * (1 - y / 16) ^ 16) : exp y ≤ e / 2 ^ 40 := by
  have part : 0 < 1 - y / 16 := by linarith
  have h := exp_le_inv_pow (y := y) (m := 16) (by norm_num) (by exact_mod_cast below)
  push_cast at h
  exact h.trans (inv_le_div_of (pow_pos part 16) (by positivity) enough)

theorem combine {A base : ℝ} {p x k n B : ℕ} (sum : A ≤ 2 ^ k * (x / 2 ^ 20)) (base0 : 0 ≤ base) (whole : base ≤ (p : ℝ) / 2 ^ 40)
    (last : (p : ℝ) ^ n * x * 2 ^ k ≤ 2 ^ (B + 40 * n + 20)) : A * base ^ n ≤ 2 ^ B := by
  have e : ((2 : ℝ) ^ 40) ^ n = 2 ^ (40 * n) := (pow_mul 2 40 n).symm
  have split : (2 : ℝ) ^ (B + 40 * n + 20) = 2 ^ B * (2 ^ (40 * n) * 2 ^ 20) := by rw [pow_add, pow_add, mul_assoc]
  have a0 : (0 : ℝ) < 2 ^ 20 := pow_pos two_pos 20
  have b0 : (0 : ℝ) < 2 ^ (40 * n) := pow_pos two_pos _
  have K0 : (0 : ℝ) < 2 ^ k := pow_pos two_pos k
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have powers : base ^ n ≤ (p : ℝ) ^ n / 2 ^ (40 * n) := by
    rw [← e, ← div_pow]; exact pow_le_pow_left₀ base0 whole n
  rw [split] at last
  generalize (2 : ℝ) ^ 20 = a at *
  generalize (2 : ℝ) ^ (40 * n) = b at *
  generalize (2 : ℝ) ^ k = K at *
  generalize (2 : ℝ) ^ B = R at *
  generalize (p : ℝ) ^ n = P at *
  calc A * base ^ n ≤ K * (x / a) * (P / b) :=
        mul_le_mul sum powers (pow_nonneg base0 n) (mul_nonneg K0.le (div_nonneg x0 a0.le))
    _ = P * x * K / (b * a) := by field_simp
    _ ≤ R := by rw [div_le_iff₀ (mul_pos b0 a0)]; exact last

end FlashProve.IdealNoise
