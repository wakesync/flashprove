-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/CheckSer.lean: the tail of the exponential series, for the cube's series Σ_k wgt_k y^k / k!.
-/
import Theory.Cube.CheckWalk
import Theory.Cube.TkpPat

set_option autoImplicit false

namespace Cube.Ck
open Finset HZ

theorem exp_tail {y : ℝ} (hy0 : 0 ≤ y) {K : ℕ} (hy : 2 * y ≤ K + 1) (n : ℕ) :
    ∑ k ∈ Ico K n, y ^ k / k.factorial ≤ 2 * (y ^ K / K.factorial) := by
  have hterm : ∀ i, y ^ (K + i) / (K + i).factorial ≤ y ^ K / K.factorial * (1 / 2) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hf : ((K + (i + 1)).factorial : ℝ) = (K + i + 1) * (K + i).factorial := by
        rw [show K + (i + 1) = (K + i) + 1 by ring, Nat.factorial_succ]; push_cast; ring
      have hpos : (0 : ℝ) < (K + i).factorial := by exact_mod_cast Nat.factorial_pos _
      have hi : (0 : ℝ) ≤ i := by positivity
      have hq : y / (K + i + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc y ^ (K + (i + 1)) / ((K + (i + 1)).factorial : ℝ) = y ^ (K + i) / (K + i).factorial * (y / (K + i + 1)) := by
            rw [hf, show K + (i + 1) = K + i + 1 by ring, pow_succ]
            field_simp
        _ ≤ y ^ K / K.factorial * (1 / 2) ^ i * (1 / 2) :=
            mul_le_mul ih hq (by positivity) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  by_cases hKn : K ≤ n
  · rw [sum_Ico_eq_sum_range]
    calc ∑ i ∈ range (n - K), y ^ (K + i) / ((K + i).factorial : ℝ) ≤ ∑ i ∈ range (n - K), y ^ K / K.factorial * (1 / 2) ^ i :=
          sum_le_sum fun i _ => hterm i
      _ = y ^ K / K.factorial * ∑ i ∈ range (n - K), (1 / 2 : ℝ) ^ i := by rw [mul_sum]
      _ ≤ y ^ K / K.factorial * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
      _ = _ := by ring
  · rw [Ico_eq_empty (by omega), sum_empty]
    positivity

end Cube.Ck
