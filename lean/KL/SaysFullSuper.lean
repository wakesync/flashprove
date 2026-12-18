-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysFullSuper.lean: what Super's attention keeps of a row with up to 8,192 keys (after SaysFull). -/
import KL.SaysCurveSuper
import KL.SuperSizes
set_option compiler.extract_closed false
namespace KL.Says
open Finset
open Super.Attention (steps falling_range)
local notation "falling" => Super.Attention.falling
theorem falling_run (x : ℕ) : falling (x + 1) = falling (1024 * (min (x / 1024) 1920 : ℕ) + 1) := by
  have s : ∀ i ≤ 16, steps.start i = if i = 0 then 0 else 1 + 131072 * (i - 1 : ℕ) := by decide +kernel
  have p (z : ℕ) : steps.piece (z + 1) = min (z / 131072 + 1) 16 := Nat.findGreatest_eq_iff.2 ⟨min_le_right _ _, fun _ => by rw [s _ (by omega), if_neg (by omega)]; omega,
    fun i a (b : i ≤ 16) => by rw [s _ b, if_neg (by omega)]; omega⟩
  have q := p (1024 * min (x / 1024) 1920); rw [Nat.cast_mul, Nat.cast_ofNat] at q
  simp only [Super.Attention.falling, p, q]
  by_cases i : x / 1024 < 1920
  · rw [show 1024 * min (x / 1024) 1920 / 131072 = x / 131072 by omega, s _ (by omega), if_neg (by omega)]
    generalize h1 : (x + 1 - _ : ℤ) / 2 ^ 10 % 2 ^ 7 = u; generalize h2 : (1024 * _ + 1 - _ : ℤ) / 2 ^ 10 % 2 ^ 7 = v
    rw [show u = v by omega]
  · rw [min_eq_right (by omega), min_eq_right (b := 16) (by omega)]; simp [Super.Attention.coarse]
def fallingTail (_ : Unit) : Bool := (List.range 1921).all fun y => let v := falling (1024 * y + 1)
  expRun 163000 1024 1920 (falling 0) v y && tailSpan (falling 0) v (if y < 1920 then under 163000 ((y + 1) * 1024) else 0) (above 163000 (min y 1920 * 1024))
theorem falling_tail (h : fallingTail ()) : IsExpToTheTail falling := by
  have p : 0 < falling 0 := by decide +kernel
  have k (x : ℕ) := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h (min (x / 1024) 1920) (List.mem_range.2 (by omega)))
  simp only [← falling_run] at k
  refine ⟨(163000 : ℕ), by norm_num, (exp_at (by norm_num) p fun x => (k x).1).imp_right fun u x m => (u x m).trans_eq (by norm_num), fun x hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · rw [div_self (by exact_mod_cast p.ne')]; norm_num
  obtain ⟨z, rfl⟩ : ∃ z : ℕ, x = z + 1 := ⟨(x - 1).toNat, by omega⟩
  exact tail_span p (k z).2 (run_ends (by norm_num) z).1 (run_ends (by norm_num) z).2
/-- With gaps below the highest score, in units of the weight at gap 0: the weights add up to the sum of exp within a third and 1/8, and keys without weight hold at most 3/16. -/
theorem IsExpToTheTail.keeps {P} (h : IsExpToTheTail P) : ∃ unit : ℝ, 64 ≤ unit ∧ ∀ t < 8192, ∀ gap : ℕ → ℤ, (∀ r, 0 ≤ gap r) → let e r := Real.exp (-gap r / unit)
    |(∑ r ∈ range (t + 1), P (gap r) : ℤ) / P 0 - ∑ r ∈ range (t + 1), e r| ≤ (∑ r ∈ range (t + 1), e r) / 3 + 1 / 8 ∧ ∑ r ∈ range (t + 1) with P (gap r) ≤ 0, e r ≤ 3 / 16 := by
  obtain ⟨u, hu, ⟨p, -⟩, b⟩ := h
  refine ⟨u, hu, fun t lt gap g => ?_⟩; intro e
  have p' : (0 : ℝ) < P 0 := by exact_mod_cast p
  have c : ((t + 1 : ℕ) : ℝ) ≤ 8192 := by exact_mod_cast lt.succ_le
  constructor
  · simp only [Int.cast_sum, sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r _ => b _ (g r)).trans ?_)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; linarith
  refine (sum_le_card_nsmul _ _ (3 / 2 ^ 17) fun r m => ?_).trans ?_
  · have z : (P (gap r) : ℝ) / P 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (mem_filter.1 m).2) p'.le
    have := (abs_le.1 (b _ (g r))).1; simp only [e]; linarith
  · have : (#{r ∈ range (t + 1) | P (gap r) ≤ 0} : ℝ) ≤ (t + 1 : ℕ) := by exact_mod_cast (card_filter_le ..).trans_eq (card_range _)
    rw [nsmul_eq_mul]; linarith
/-- **Full attention in Super's kinds.** The weights keep the row as above, and the divisor is at least 64, so its rounding down errs by 1/64 at most. -/
theorem Hybrid.keeps (h : IsExpToTheTail falling) : ∃ unit : ℝ, 64 ≤ unit ∧ ∀ t < 8192, ∀ gap : ℕ → ℤ, (∀ r, 0 ≤ gap r) →
    let e r := Real.exp (-gap r / unit); let total := ∑ r ∈ range (t + 1), falling (gap r)
    |total / falling 0 - ∑ r ∈ range (t + 1), e r| ≤ (∑ r ∈ range (t + 1), e r) / 3 + 1 / 8 ∧ ∑ r ∈ range (t + 1) with falling (gap r) ≤ 0, e r ≤ 3 / 16 ∧ (0 < total → 64 ≤ 2 ^ 41 / total) :=
  h.keeps.imp fun _ k => ⟨k.1, fun t lt gap g => ⟨(k.2 t lt gap g).1, (k.2 t lt gap g).2, fun pos => Int.le_ediv_of_mul_le pos (by
    have : ∑ r ∈ range (t + 1), falling (gap r) ≤ (t + 1 : ℕ) * 2 ^ 22 := (sum_le_card_nsmul _ _ _ fun _ _ => falling_range.2.1).trans (by simp)
    omega)⟩⟩
end KL.Says
