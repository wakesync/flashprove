-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/CkCoef.lean: the coefficient of a part, coef M s w: by the series at y, and, for small s, by truncated powers in integers.
-/
import Theory.Cube2.CkCube
import Theory.Cube.Moment
import Theory.Cube.CheckSer

set_option autoImplicit false

namespace Cube2.Ck
open Finset HZ Cube Cube.Ck Cube2
open scoped Polynomial

/-! ## By the series at y -/

theorem coef_le_series {M s : ℕ} {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) {y P : ℝ} (hy : 0 < y)
    (hP : ∑ k ∈ range (s + 1), w k * y ^ k / k.factorial ≤ P) : coef M s w ≤ P ^ M / y ^ s := by
  have h1 := egf (M := M) (s := s) w hw hy.le
  have hs : 0 ≤ ∑ k ∈ range (s + 1), w k * y ^ k / k.factorial :=
    sum_nonneg fun k _ => div_nonneg (mul_nonneg (hw k) (pow_nonneg hy.le k)) (by positivity)
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  unfold coef
  rw [div_le_div_iff₀ hf (pow_pos hy s)]
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hP M) hf.le

/-! ## By truncated powers -/

/-- The series of a part as a polynomial, below degree n. -/
noncomputable def pW (n : ℕ) (w : ℕ → ℝ) : ℝ[X] := ∑ k ∈ range n, Polynomial.C (w k / k.factorial) * Polynomial.X ^ k

theorem pW_coeff (n : ℕ) (w : ℕ → ℝ) (t : ℕ) : (pW n w).coeff t = if t < n then w t / t.factorial else 0 := by
  unfold pW
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp

/-- The coefficient of the M-th power bounds coef. -/
theorem coef_le_coeff {M s n : ℕ} {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (hs : s < n) : coef M s w ≤ ((pW n w) ^ M).coeff s := by
  classical
  have hmaps : ∀ β ∈ (univ : Finset (Fin s → Fin M)),
      (fun b => Tkp.fib β b) ∈ Fintype.piFinset fun _ : Fin M => range n :=
    fun β _ => Fintype.mem_piFinset.2 fun b => mem_range.2 (lt_of_le_of_lt ((card_le_univ _).trans (by simp)) hs)
  have hL : (∑ β : Fin s → Fin M, ∏ b, w #{j | β j = b}) =
      ∑ κ ∈ Fintype.piFinset (fun _ : Fin M => range n), (Tkp.cnt s κ : ℝ) * ∏ b, w (κ b) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun κ _ => ?_
    have hin : ∀ β ∈ ({β ∈ (univ : Finset (Fin s → Fin M)) | (fun b => Tkp.fib β b) = κ}),
        ∏ b, w #{j | β j = b} = ∏ b, w (κ b) := fun β hβ => prod_congr rfl fun b _ => by
      have h := congrFun (mem_filter.1 hβ).2 b
      rw [← h]
      rfl
    rw [sum_congr rfl hin, sum_const, nsmul_eq_mul]
    rfl
  have hR : (pW n w) ^ M = ∑ κ ∈ Fintype.piFinset (fun _ : Fin M => range n),
      ∏ b, (Polynomial.C (w (κ b) / (κ b).factorial) * Polynomial.X ^ κ b) := by
    rw [← Fin.prod_const M (pW n w)]
    unfold pW
    rw [prod_univ_sum]
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  unfold coef
  rw [hL, hR, Polynomial.finset_sum_coeff, sum_div]
  refine sum_le_sum fun κ _ => ?_
  have hprod : ∏ b, (Polynomial.C (w (κ b) / (κ b).factorial) * Polynomial.X ^ κ b) =
      Polynomial.C (∏ b, (w (κ b) / (κ b).factorial)) * (Polynomial.X : ℝ[X]) ^ (∑ b, κ b) := by
    rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
  rw [hprod, Polynomial.coeff_C_mul_X_pow]
  by_cases hsum : ∑ b, κ b = s
  · rw [if_pos hsum.symm, prod_div_distrib, div_le_div_iff₀ hf (prod_pos fun b _ => by positivity)]
    have hc : (Tkp.cnt s κ : ℝ) * ∏ b, ((κ b).factorial : ℝ) ≤ s.factorial := by exact_mod_cast Tkp.cnt_mul_le s κ
    have hW : 0 ≤ ∏ b, w (κ b) := prod_nonneg fun b _ => hw _
    calc (Tkp.cnt s κ : ℝ) * (∏ b, w (κ b)) * ∏ b, ((κ b).factorial : ℝ) =
        (∏ b, w (κ b)) * ((Tkp.cnt s κ : ℝ) * ∏ b, ((κ b).factorial : ℝ)) := by ring
      _ ≤ (∏ b, w (κ b)) * s.factorial := mul_le_mul_of_nonneg_left hc hW
  · rw [if_neg (Ne.symm hsum), Tkp.cnt_zero_of hsum]
    simp

end Cube2.Ck
