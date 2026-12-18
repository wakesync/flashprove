-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.EvalLosses

open Statements KL.Eval Finset

theorem Proofs.Facts.largest_is (score : ℕ → ℤ) (t : ℕ) : (∃ j ≤ t, score j = largest score t) ∧ ∀ j ≤ t, score j ≤ largest score t := by
  induction t with
  | zero => simp [largest]
  | succ t ih =>
    obtain ⟨⟨j, le, e⟩, top⟩ := ih
    refine ⟨?_, fun k m => m.eq_or_lt.elim (fun q => by subst q; exact le_max_right ..) fun l => (top k (by omega)).trans (le_max_left ..)⟩
    rcases le_total (largest score t) (score (t + 1)) with h | h
    exacts [⟨_, le_rfl, (max_eq_right h).symm⟩, ⟨j, by omega, e.trans (max_eq_left h).symm⟩]

theorem Proved.softmaxLosesLittle : delta% Statements.Goal.softmaxLosesLittle := by
  rintro f ⟨pos, n, big, near⟩
  refine ⟨n, big, fun t lt score => ?_⟩
  intro s p P y Y
  obtain ⟨⟨best, within, first⟩, top⟩ := Proofs.Facts.largest_is score t
  have p' : (0 : ℝ) < f 0 := by exact_mod_cast pos
  have c : ((t + 1 : ℕ) : ℝ) ≤ 8192 := by exact_mod_cast lt.succ_le
  have each j (h : j ∈ range (t + 1)) : |p j / f 0 - y j| ≤ min (y j / 16 + 1 / 2 ^ 12) (y j / 3 + 1 / 2 ^ 16) ∧ y j ≤ 1 := by
    have le : score j ≤ s := top j (Nat.le_of_lt_succ (mem_range.1 h))
    have e : y j = Real.exp (-(s - score j : ℤ) / n) := by simp only [y]; push_cast; rw [neg_sub]
    exact ⟨e ▸ near _ (sub_nonneg.2 le), Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast sub_nonpos.2 le) (by linarith))⟩
  have sum : |P / f 0 - Y| ≤ Y / 3 + 1 / 8 := by
    simp only [P, Y, Int.cast_sum, sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r h => (each r h).1.trans (min_le_right ..)).trans ?_)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; linarith
  refine ⟨sum, ?_, fun σ hσ => ?_⟩
  · refine (sum_le_card_nsmul _ _ (3 / 2 ^ 17) fun r k => ?_).trans ?_
    · have z : (p r : ℝ) / f 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (mem_filter.1 k).2) p'.le
      have := (abs_le.1 ((each r (mem_filter.1 k).1).1.trans (min_le_right ..))).1; linarith
    · have : (#{r ∈ range (t + 1) | p r ≤ 0} : ℝ) ≤ (t + 1 : ℕ) := by exact_mod_cast (card_filter_le ..).trans_eq (card_range _)
      rw [nsmul_eq_mul]; linarith
  have one : 1 ≤ Y := le_of_eq_of_le (by simp [y, s, first])
    (single_le_sum (f := y) (fun _ _ => (Real.exp_pos _).le) (mem_range.2 (Nat.lt_succ_of_le within)))
  have some : 0 < P := by
    have : (0 : ℝ) < P / f 0 := by have := (abs_le.1 sum).1; linarith
    exact_mod_cast (div_pos_iff_of_pos_right p').1 this
  have most r (k : r ∈ range (t + 1)) : 8 * p r ≤ 9 * f 0 := by
    have := (abs_le.1 ((each r k).1.trans (min_le_left ..))).2; have := (each r k).2
    have : (p r : ℝ) / f 0 ≤ 9 / 8 := by linarith
    rw [div_le_iff₀ p'] at this; have : (8 : ℝ) * p r ≤ 9 * f 0 := by linarith
    exact_mod_cast this
  have : 8 * P ≤ (t + 1 : ℕ) * (9 * f 0) := by rw [mul_sum]; simpa using sum_le_card_nsmul (range (t + 1)) _ _ most
  have : ((t + 1 : ℕ) : ℤ) * (9 * f 0) ≤ 8192 * (9 * f 0) := mul_le_mul_of_nonneg_right (by exact_mod_cast lt.succ_le) (by omega)
  exact Int.le_ediv_of_mul_le some (by linarith)
