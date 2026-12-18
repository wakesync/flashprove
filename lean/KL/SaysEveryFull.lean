-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysEveryFull.lean: the divisor stays fine where segments are joined. -/
import KL.CardsSays
namespace KL.Says.Joined
open Finset
theorem _root_.KL.Says.IsGeometric.le_first {G} (g : IsGeometric G) (e) : G e ≤ G 0 := by
  obtain _ | e := e; · rfl
  obtain ⟨a, b, c, -⟩ := g.ratio; have y := (abs_le.1 (g.2 (e + 1)).2).2
  have : (G 1 / G 0 : ℝ) ^ (e + 1) ≤ 3 / 4 := (pow_le_of_le_one (by linarith) (by linarith) e.succ_ne_zero).trans c
  have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ G 0 by linarith)
  exact_mod_cast (show (G (e + 1) : ℝ) ≤ G 0 by linarith)
/-- **With so many more bits for so many doublings of the keys, the divisor is at least 16**, as on one chunk (Ints.Full.keeps). -/
theorem divisor {H : Ints.Heads} {heads chunk n live more t : ℕ} {step G score} (pos : 0 < n) (h : Ints.Full H heads chunk) (j : IsJoined H.curve step G n) (g : G 0 = 2 ^ live) (few : t < chunk * 2 ^ more) :
    let total := ∑ r ∈ range (t + 1), weight H.curve step G n t score r; ∀ k < heads, 0 < total → 16 ≤ (2 * (H.scale k * 2 ^ (live + more)) + H.near * total) / (2 * total) := by
  intro total k m some
  obtain ⟨-, -, near, s⟩ := h; obtain ⟨⟨wide, f, geo⟩, -⟩ := j
  have p := f.1.1; have p' : (0 : ℝ) < H.curve 0 := by exact_mod_cast p
  have l := geo.ratio.2.2.2; have up : 0 < step := by rw [le_div_iff₀ l] at wide; exact_mod_cast (show (0 : ℝ) < step by linarith)
  have one r (m : r ∈ range (t + 1)) : 8 * weight H.curve step G n t score r ≤ 2 ^ live * (9 * H.curve 0) := by
    have z := sub_nonneg.2 (steps_is (score := score) pos up (Nat.le_of_lt_succ (mem_range.1 m))).1
    rw [weight, mul_left_comm, ← g]; generalize (_ - _ - _ : ℤ) = x at z ⊢
    have y := (abs_le.1 (f.1.2 x z)).2
    have : Real.exp (-x / (step / Real.log (G 0 / G 1))) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by exact_mod_cast z)) (by linarith))
    have : (H.curve x : ℝ) / H.curve 0 ≤ 9 / 8 := by linarith
    rw [div_le_iff₀ p'] at this; have : (8 : ℝ) * H.curve x ≤ 9 * H.curve 0 := by linarith
    have := (f.2 x z).1.1
    exact mul_le_mul (geo.le_first _) (by assumption_mod_cast) (by omega) (geo.2 0).1
  have a : 8 * total ≤ (t + 1 : ℕ) * (2 ^ live * (9 * H.curve 0)) := by rw [mul_sum]; simpa using sum_le_card_nsmul (range (t + 1)) _ _ one
  have b : ((t + 1 : ℕ) : ℤ) * (2 ^ live * (9 * H.curve 0)) ≤ chunk * 2 ^ more * (2 ^ live * (9 * H.curve 0)) := mul_le_mul_of_nonneg_right (by exact_mod_cast few.succ_le) (by positivity)
  have c := mul_le_mul_of_nonneg_right (s k m) (show (0 : ℤ) ≤ 2 ^ (live + more) by positivity); have := mul_nonneg near some.le
  refine Int.le_ediv_of_mul_le (by omega) ?_; rw [pow_add] at c ⊢; linarith
end KL.Says.Joined
