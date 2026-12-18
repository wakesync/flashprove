-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PrimeCount.lean: how many primes can be drawn, by Chebyshev's bounds. -/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
namespace KL.Primes
open Finset Real Chebyshev ArithmeticFunction
open scoped Nat

theorem log_factorial (N : ℕ) : ∀ n ≤ N, Real.log n ! = ∑ d ∈ Ioc 0 N, Λ d * (n / d : ℕ)
  | 0, _ => by simp
  | n + 1, h => by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), log_factorial N n (by omega), ← vonMangoldt_sum,
      show (n + 1).divisors = {d ∈ Ioc 0 N | d ∣ n + 1} from ?_, sum_filter, ← sum_add_distrib]
    · refine sum_congr rfl fun d _ => ?_
      rw [Nat.succ_div]; split <;> simp [mul_add, add_comm]
    · ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      exact ⟨fun g => ⟨⟨Nat.pos_of_dvd_of_pos g.1 n.succ_pos, (Nat.le_of_dvd n.succ_pos g.1).trans h⟩, g.1⟩, fun g => ⟨g.2, n.succ_ne_zero⟩⟩
theorem factorial_ge {n : ℕ} (h : 0 < n) : n * Real.log n - n ≤ Real.log n ! := by
  have h1 := Stirling.le_log_factorial_stirling h.ne'
  have h2 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h3 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.two_le_pi])
  linarith
theorem factorial_le {n : ℕ} (h : 0 < n) : Real.log n ! ≤ n * Real.log n - n + Real.log n + 1 := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have h0 : (0 : ℝ) < n := by exact_mod_cast h
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / (n + 1) by positivity)
    rw [Real.log_div h0.ne' (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ n + 1 by positivity)
    rw [show ((n : ℝ) + 1) * (n / (n + 1) - 1) = -1 by field_simp; ring] at h2
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast; linarith
theorem log_small {x : ℝ} (h0 : 0 < x) (h : x ≤ 2 ^ 126) : Real.log x ≤ 87.34 := by
  have := Real.log_le_log h0 h
  rw [Real.log_pow] at this
  push_cast at this; linarith [log_two_lt_d9]
theorem factorial_near (k : ℕ) {m : ℕ} (hk : 0 < k) (hk' : k ≤ 30) (h : 0 < m) (hm : m ≤ 2 ^ 121) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 89 ∧ Real.log (k * m)! = k * (m * Real.log k) + k * (m * Real.log m) - k * m + e := by
  have h0 := Nat.mul_pos hk h
  have h1 := factorial_ge h0
  have h2 := factorial_le h0
  have h3 := log_small (x := (k * m : ℕ)) (by exact_mod_cast h0) (by exact_mod_cast (Nat.mul_le_mul hk' hm).trans (by norm_num))
  refine ⟨Real.log (k * m)! - ((k * m : ℕ) * Real.log (k * m : ℕ) - (k * m : ℕ)), by linarith, by linarith, ?_⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]; ring
noncomputable def V (m : ℕ) : ℝ := Real.log (30 * m)! - Real.log (15 * m)! - Real.log (10 * m)! - Real.log (6 * m)! + Real.log (1 * m)!
theorem V_near {m : ℕ} (h : 0 < m) (hm : m ≤ 2 ^ 121) : 27.6387 * m - 267 ≤ V m ∧ V m ≤ 27.6388 * m + 178 := by
  obtain ⟨e1, a1, b1, h1⟩ := factorial_near 30 (by norm_num) (by norm_num) h hm
  obtain ⟨e2, a2, b2, h2⟩ := factorial_near 15 (by norm_num) (by norm_num) h hm
  obtain ⟨e3, a3, b3, h3⟩ := factorial_near 10 (by norm_num) (by norm_num) h hm
  obtain ⟨e4, a4, b4, h4⟩ := factorial_near 6 (by norm_num) (by norm_num) h hm
  obtain ⟨e5, a5, b5, h5⟩ := factorial_near 1 (by norm_num) (by norm_num) h hm
  have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [← Real.log_mul] <;> norm_num
  have l10 : Real.log 10 = Real.log 2 + Real.log 5 := by rw [← Real.log_mul] <;> norm_num
  have l15 : Real.log 15 = Real.log 3 + Real.log 5 := by rw [← Real.log_mul] <;> norm_num
  have l30 : Real.log 30 = Real.log 2 + Real.log 15 := by rw [← Real.log_mul] <;> norm_num
  have e : V m = (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) * m + (e1 - e2 - e3 - e4 + e5) := by
    rw [V, h1, h2, h3, h4, h5]; push_cast; rw [l30, l15, l10, l6, Real.log_one]; ring
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have lo := mul_le_mul_of_nonneg_right (show 27.6387 ≤ 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5 by
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]) m0
  have hi := mul_le_mul_of_nonneg_right (show 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5 ≤ 27.6388 by
    linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9]) m0
  constructor <;> linarith
def weight (t : ℕ) : ℕ := t + t / 30 - (t / 2 + t / 3 + t / 5)
theorem weight_spec (t : ℕ) : t / 2 + t / 3 + t / 5 ≤ t + t / 30 ∧ weight t ≤ 1 := by
  unfold weight; omega
theorem V_eq (m : ℕ) : V m = ∑ d ∈ Ioc 0 (30 * m), Λ d * weight (30 * m / d) := by
  have cut (k j d : ℕ) (h : k * j = 30) : k * m / d = 30 * m / d / j := by
    rw [Nat.div_div_eq_div_mul, ← h, mul_right_comm, Nat.mul_div_mul_right _ _ (by rcases j with _ | j <;> omega)]
  rw [V, log_factorial (30 * m) _ le_rfl, log_factorial (30 * m) (15 * m) (by omega), log_factorial (30 * m) (10 * m) (by omega),
    log_factorial (30 * m) (6 * m) (by omega), log_factorial (30 * m) (1 * m) (by omega)]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [cut 15 2 d rfl, cut 10 3 d rfl, cut 6 5 d rfl, cut 1 30 d rfl, weight, Nat.cast_sub (weight_spec _).1]
  simp only [Nat.cast_add]; ring
theorem psi_nat (n : ℕ) : ψ n = ∑ d ∈ Ioc 0 n, Λ d := by rw [psi, Nat.floor_natCast]
theorem psi_lower {m : ℕ} (h : 0 < m) (hm : m ≤ 2 ^ 121) : 27.6387 * m - 267 ≤ ψ (30 * m : ℕ) := by
  refine (V_near h hm).1.trans ?_
  rw [V_eq, psi_nat]
  exact sum_le_sum fun d _ => mul_le_of_le_one_right vonMangoldt_nonneg (by exact_mod_cast (weight_spec _).2)
theorem psi_upper {m : ℕ} (h : 0 < m) (hm : m ≤ 2 ^ 121) : ψ (30 * m : ℕ) ≤ 27.6388 * m + 178 + ψ (5 * m : ℕ) := by
  refine le_trans ?_ (add_le_add_left (V_near h hm).2 _)
  rw [V_eq, psi_nat, psi_nat, ← sum_Ioc_consecutive _ (Nat.zero_le (5 * m)) (by omega : 5 * m ≤ 30 * m), add_comm]
  refine add_le_add_left (le_trans (sum_le_sum fun d hd => ?_) (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le (5 * m)))
    fun d _ _ => mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))) _
  obtain ⟨h1, h2⟩ := mem_Ioc.1 hd
  have h3 : 0 < 30 * m / d := Nat.div_pos h2 (by omega)
  have h4 : 30 * m / d < 6 := Nat.div_lt_of_lt_mul (by omega)
  rw [show weight (30 * m / d) = 1 by unfold weight; omega, Nat.cast_one, mul_one]
theorem psi_top {m : ℕ} (h : 0 < m) (hm : 1296 * m ≤ 2 ^ 121) : ψ (30 * (1296 * m) : ℕ) ≤ 43006 * m + 890 := by
  have h1 := psi_upper (m := 1296 * m) (by omega) (by omega)
  have h2 := psi_upper (m := 216 * m) (by omega) (by omega)
  have h3 := psi_upper (m := 36 * m) (by omega) (by omega)
  have h4 := psi_upper (m := 6 * m) (by omega) (by omega)
  have h5 := psi_upper (m := m) (by omega) (by omega)
  have h6 := psi_le_const_mul_self (x := (5 * m : ℕ)) (Nat.cast_nonneg _)
  have l4 : Real.log 4 = Real.log 2 + Real.log 2 := by rw [← Real.log_mul] <;> norm_num
  have h7 := mul_le_mul_of_nonneg_right (show Real.log 4 + 4 ≤ 5.4 by linarith [log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) (5 * m))
  rw [show 5 * (1296 * m) = 30 * (216 * m) by ring] at h1
  rw [show 5 * (216 * m) = 30 * (36 * m) by ring] at h2
  rw [show 5 * (36 * m) = 30 * (6 * m) by ring] at h3
  rw [show 5 * (6 * m) = 30 * m by ring] at h4
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast at *; linarith
theorem theta_gap {x y : ℕ} (h : x ≤ y) (hy : y ≤ 2 ^ 126) : θ y ≤ θ x + #{q ∈ Ioc x y | q.Prime} * 87.34 := by
  rw [theta, theta, Nat.floor_natCast, Nat.floor_natCast, sum_filter, sum_filter, ← sum_Ioc_consecutive _ (Nat.zero_le x) h, ← sum_filter (s := Ioc x y), ← nsmul_eq_mul]
  refine add_le_add_right (sum_le_card_nsmul _ _ _ fun q hq => log_small ?_ ?_) _
  · exact_mod_cast (mem_filter.1 hq).2.pos
  · exact_mod_cast (mem_Ioc.1 (mem_filter.1 hq).1).2.trans hy
/-- 29 * 2 ^ 113 is over 2 ^ 117.85. -/
theorem count {x y : ℕ} (hx : x = 2 ^ 125) (hy : y = 30 * 2 ^ 121) : 29 * 2 ^ 113 ≤ #{q ∈ Ioc x y | q.Prime} := by
  have h1 := theta_gap (x := x) (y := y) (by omega) (by omega)
  have h2 := psi_lower (m := 2 ^ 121) (by norm_num) le_rfl
  have h3 := psi_top (m := 2 ^ 125 / 38880 + 1) (by norm_num) (by norm_num)
  have h4 : θ x ≤ ψ (30 * (1296 * (2 ^ 125 / 38880 + 1)) : ℕ) := (theta_le_psi x).trans (psi_mono (Nat.cast_le.2 (by omega)))
  have y1 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
  have y2 : (y : ℝ) ≤ 2 ^ 126 := by exact_mod_cast (by omega : y ≤ 2 ^ 126)
  have h5 := psi_sub_theta_le y1
  have h6 : √y ≤ 2 ^ 63 := Real.sqrt_le_iff.2 ⟨by positivity, y2.trans_eq (by norm_num)⟩
  have h7 : 2 * √y * Real.log y ≤ 2 * 2 ^ 63 * 87.34 := by
    have := log_small (by linarith) y2
    have := Real.log_nonneg y1
    gcongr
  rw [← hy] at h2
  have h8 := h4.trans h3
  generalize #{q ∈ Ioc x y | q.Prime} = c at *
  rw [← Nat.cast_le (α := ℝ)]
  norm_num at h2 h8
  push_cast
  linarith
end KL.Primes
