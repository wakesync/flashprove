-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseTokenSums.lean: real sums behind the bound for one position: Bernoulli's inequality for 1 - e^-a, a geometric sum, and a summation by parts.
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.GeomSum

set_option autoImplicit false

namespace FlashProve.IdealNoise
open Finset

theorem one_sub_exp_le_ratio {a b : ℝ} (b0 : 0 < b) (ab : b ≤ a) : 1 - Real.exp (-a) ≤ a / b * (1 - Real.exp (-b)) := by
  have p1 : 1 ≤ a / b := (one_le_div b0).2 ab
  have h := one_add_mul_self_le_rpow_one_add (s := Real.exp (-b) - 1) (by linarith [Real.exp_pos (-b)]) p1
  have e : (1 + (Real.exp (-b) - 1)) ^ (a / b) = Real.exp (-a) := by
    rw [add_sub_cancel, ← Real.exp_mul]
    congr 1
    field_simp
  rw [e] at h
  linarith

theorem phi_le {r x : ℝ} (rx : r ≤ x) (x0 : 0 ≤ x) (x1 : x < 1) (n : ℕ) :
    (1 - r) * ∑ j ∈ range n, x ^ j + x ^ n ≤ (1 - r) / (1 - x) := by
  have hx : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hx]
  have g : (∑ j ∈ range n, x ^ j) * (1 - x) = 1 - x ^ n := geom_sum_mul_neg x n
  have p : 0 ≤ x ^ n := pow_nonneg x0 n
  calc ((1 - r) * ∑ j ∈ range n, x ^ j + x ^ n) * (1 - x)
      = (1 - r) * ((∑ j ∈ range n, x ^ j) * (1 - x)) + x ^ n * (1 - x) := by ring
    _ = (1 - r) - x ^ n * (x - r) := by rw [g]; ring
    _ ≤ 1 - r := by nlinarith

theorem abel_total (r A M : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (r ^ j - r ^ (j + 1)) * (M * A ^ (j + 1) + 2) + r ^ n * (M * A ^ (n + 1) + 2) =
      M * A * ((1 - r) * ∑ j ∈ range n, (r * A) ^ j + (r * A) ^ n) + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linear_combination ih

theorem steps (r : ℝ) (d n : ℕ) :
    ∑ j ∈ range n, (r ^ j - r ^ (j + 1)) * (if d ≤ j then 1 else 0) = if d ≤ n then r ^ d - r ^ n else 0 := by
  induction n with
  | zero => by_cases h : d = 0 <;> simp [h]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h1 : d ≤ n
    · have h2 : d ≤ n + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : d ≤ n + 1
      · have h3 : d = n + 1 := by omega
        subst h3
        simp
      · simp [h1, h2]

end FlashProve.IdealNoise
