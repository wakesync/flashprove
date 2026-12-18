-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysFull.lean: what attention in integers keeps of a row with up to 8,192 keys. -/
import KL.CardsSays
namespace KL.Says.Ints
open Finset
/-- **Full attention, as far as ten bits give it.** With gaps below the highest score, in units of the weight at gap 0: the weights add up to the sum of exp within a third and 1/8,
keys without weight hold at most 3/16, and the divisor is at least 16. -/
theorem Full.keeps {H : Heads} {heads rows} (h : Full H heads rows) : ∃ unit : ℝ, 64 ≤ unit ∧ ∀ t < rows, ∀ gap : ℕ → ℤ, (∀ r, 0 ≤ gap r) →
    let e r := Real.exp (-gap r / unit); let total := ∑ r ∈ range (t + 1), H.curve (gap r)
    |total / H.curve 0 - ∑ r ∈ range (t + 1), e r| ≤ (∑ r ∈ range (t + 1), e r) / 3 + 1 / 8 ∧ ∑ r ∈ range (t + 1) with H.curve (gap r) ≤ 0, e r ≤ 3 / 16 ∧
    ∀ n < heads, 0 < total → 16 ≤ (2 * H.scale n + H.near * total) / (2 * total) := by
  obtain ⟨few, ⟨u, hu, ⟨p, a⟩, b⟩, near, s⟩ := h
  refine ⟨u, hu, fun t lt gap g => ?_⟩; intro e total
  have p' : (0 : ℝ) < H.curve 0 := by exact_mod_cast p
  have c : ((t + 1 : ℕ) : ℝ) ≤ 8192 := by exact_mod_cast lt.succ_le.trans few
  refine ⟨?_, ?_, fun n m pos => Int.le_ediv_of_mul_le (by omega) ?_⟩
  · simp only [total, Int.cast_sum, sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r _ => b _ (g r)).trans ?_)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; linarith
  · refine (sum_le_card_nsmul _ _ (3 / 2 ^ 17) fun r m => ?_).trans ?_
    · have z : (H.curve (gap r) : ℝ) / H.curve 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (mem_filter.1 m).2) p'.le
      have := (abs_le.1 (b _ (g r))).1; simp only [e]; linarith
    · have : (#{r ∈ range (t + 1) | H.curve (gap r) ≤ 0} : ℝ) ≤ (t + 1 : ℕ) := by exact_mod_cast (card_filter_le ..).trans_eq (card_range _)
      rw [nsmul_eq_mul]; linarith
  have one r : 8 * H.curve (gap r) ≤ 9 * H.curve 0 := by
    have x : Real.exp (-gap r / u) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by exact_mod_cast g r)) (by linarith))
    have y := (abs_le.1 (a _ (g r))).2; have : (H.curve (gap r) : ℝ) / H.curve 0 ≤ 9 / 8 := by linarith
    rw [div_le_iff₀ p'] at this; have : (8 : ℝ) * H.curve (gap r) ≤ 9 * H.curve 0 := by linarith
    exact_mod_cast this
  have : 8 * total ≤ (t + 1 : ℕ) * (9 * H.curve 0) := by rw [mul_sum]; simpa using sum_le_card_nsmul (range (t + 1)) _ _ fun r _ => one r
  have : ((t + 1 : ℕ) : ℤ) * (9 * H.curve 0) ≤ rows * (9 * H.curve 0) := mul_le_mul_of_nonneg_right (by exact_mod_cast lt.succ_le) (by omega)
  have := s n m; have := mul_nonneg near pos.le; linarith
end KL.Says.Ints
