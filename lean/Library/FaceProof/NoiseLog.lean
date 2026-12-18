-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/NoiseLog.lean: the integer logarithm of Face/Noise is near the real one, and the rounding to 24 bits is near its input.
-/
import Face.Noise
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace FlashProve.NoiseTable
open Real

theorem log_near {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) : |log a - log b| ≤ |a - b| / c := by
  have one : ∀ {x y : ℝ}, c ≤ x → c ≤ y → log x - log y ≤ |x - y| / c := fun {x y} hx hy => by
    have x0 : 0 < x := hc.trans_le hx
    have y0 : 0 < y := hc.trans_le hy
    rw [← log_div x0.ne' y0.ne']
    refine (log_le_sub_one_of_pos (div_pos x0 y0)).trans ?_
    rw [div_sub_one y0.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) y0.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hc hy)
  refine abs_sub_le_iff.2 ⟨one ha hb, ?_⟩
  rw [abs_sub_comm]
  exact one hb ha

/-- One squaring keeps the mantissa in its range and loses little. -/
theorem square_step {m : ℕ} (low : 2 ^ 63 ≤ m) (high : m < 2 ^ 64) :
    let bit : ℕ := m ^ 2 / 2 ^ 127
    let next : ℕ := m ^ 2 / 2 ^ (63 + bit)
    2 ^ 63 ≤ next ∧ next < 2 ^ 64 ∧ log next + (63 + bit : ℕ) * log 2 ≤ 2 * log m ∧
      2 * log m ≤ log next + (63 + bit : ℕ) * log 2 + 1 / 2 ^ 63 := by
  intro bit next
  have a : 2 ^ 126 ≤ m ^ 2 := (Nat.pow_le_pow_left low 2).trans' (by norm_num)
  have b : m ^ 2 < 2 ^ 128 := (Nat.pow_lt_pow_left high two_ne_zero).trans_le (by norm_num)
  have range : 2 ^ 63 ≤ next ∧ next < 2 ^ 64 := by
    have : bit = 0 ∨ bit = 1 := by simp only [bit]; omega
    have e : bit = m ^ 2 / 2 ^ 127 := rfl
    rcases this with h | h <;> simp only [next, h] <;> omega
  have pos : 0 < 2 ^ (63 + bit) := by positivity
  have under : next * 2 ^ (63 + bit) ≤ m ^ 2 := Nat.div_mul_le_self _ _
  have over : m ^ 2 ≤ (next + 1) * 2 ^ (63 + bit) := ((Nat.div_lt_iff_lt_mul pos).1 (Nat.lt_succ_self _)).le
  have n63 : (2 : ℝ) ^ 63 ≤ next := by exact_mod_cast range.1
  have n0 : (0 : ℝ) < next := lt_of_lt_of_le (by positivity) n63
  have m0 : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by positivity) low
  have sq : 2 * log m = log ((m : ℝ) ^ 2) := by rw [log_pow]; norm_num
  have prod : ∀ x : ℝ, 0 < x → log x + (63 + bit : ℕ) * log 2 = log (x * 2 ^ (63 + bit)) := fun x hx => by
    rw [log_mul hx.ne' (by positivity), log_pow]
  refine ⟨range.1, range.2, ?_, ?_⟩
  · rw [sq, prod _ n0]
    exact log_le_log (by positivity) (by exact_mod_cast under)
  · have step := (abs_le.1 (log_near (a := next + 1) (b := next) (c := 2 ^ 63) (by positivity) (by linarith) n63)).2
    rw [add_sub_cancel_left, abs_one] at step
    have : log ((m : ℝ) ^ 2) ≤ log ((next + 1) * 2 ^ (63 + bit)) := log_le_log (by positivity) (by exact_mod_cast over)
    rw [← prod _ (by linarith)] at this
    linarith

theorem bits_near (n : ℕ) : ∀ {m : ℕ} (found : ℕ), 2 ^ 63 ≤ m → m < 2 ^ 64 →
    logarithmBits n m found * log 2 ≤ 2 ^ n * ((found - 63 : ℝ) * log 2 + log m) ∧
    2 ^ n * ((found - 63 : ℝ) * log 2 + log m) ≤ (logarithmBits n m found + 1) * log 2 + 2 ^ n / 2 ^ 63 := by
  induction n with
  | zero =>
    intro m found low high
    have a : log (2 ^ 63) ≤ log m := log_le_log (by positivity) (by exact_mod_cast low)
    have b : log m ≤ log (2 ^ 64) := log_le_log (by exact_mod_cast lt_of_lt_of_le (by positivity) low) (by exact_mod_cast high.le)
    rw [log_pow] at a b
    simp only [logarithmBits]
    push_cast at a b
    constructor
    · linarith
    · have : (0 : ℝ) < 2 ^ 0 / 2 ^ 63 := by positivity
      linarith
  | succ n ih =>
    intro m found low high
    obtain ⟨l, h, a, b⟩ := square_step low high
    obtain ⟨c, d⟩ := ih (2 * found + m ^ 2 / 2 ^ 127) l h
    rw [logarithmBits]
    generalize m ^ 2 / 2 ^ 127 = bit at *
    generalize logarithmBits n (m ^ 2 / 2 ^ (63 + bit)) (2 * found + bit) = r at *
    generalize log ((m ^ 2 / 2 ^ (63 + bit) : ℕ) : ℝ) = next at *
    push_cast at a b c d
    have p : (0 : ℝ) < 2 ^ n := by positivity
    have a' := mul_le_mul_of_nonneg_left a p.le
    have b' := mul_le_mul_of_nonneg_left b p.le
    rw [pow_succ]
    constructor
    · linarith
    · linarith

theorem bitLength_spec {y : ℕ} (pos : 0 < y) : 2 ^ (bitLength y - 1) ≤ y ∧ y < 2 ^ bitLength y ∧ 0 < bitLength y := by
  unfold bitLength
  rw [if_neg pos.ne']
  exact ⟨Nat.log2_self_le pos.ne', Nat.lt_log2_self, Nat.succ_pos _⟩

theorem bitLength_le {y j : ℕ} (h : y < 2 ^ j) : bitLength y ≤ j := by
  unfold bitLength
  split
  · exact Nat.zero_le _
  · exact (Nat.log2_lt ‹_›).2 h

/-- **The integer logarithm.** -/
theorem logarithmBelow_near {k y : ℕ} (pos : 0 < y) (below : y ≤ 2 ^ k) (short : y < 2 ^ 64) :
    |(logarithmBelow k y : ℝ) - 2 ^ 48 * (k * log 2 - log y)| ≤ 2 + 2 ^ 18 * (k * log 2 - log y) := by
  obtain ⟨l, h, p⟩ := bitLength_spec pos
  have le := bitLength_le short
  unfold logarithmBelow
  dsimp only
  obtain ⟨n, hn⟩ : ∃ n, bitLength y = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos p).symm⟩
  rw [hn] at l h le ⊢
  rw [Nat.add_sub_cancel] at l ⊢
  have split : 2 ^ n * 2 ^ (63 - n) = 2 ^ 63 := by rw [← pow_add]; congr 1; omega
  have low : 2 ^ 63 ≤ y * 2 ^ (63 - n) := split ▸ Nat.mul_le_mul_right _ l
  have high : y * 2 ^ (63 - n) < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos (63 - n))
    rw [pow_succ, mul_right_comm, split] at this
    omega
  obtain ⟨a, b⟩ := bits_near 48 0 low high
  generalize logarithmBits 48 (y * 2 ^ (63 - n)) 0 = r at *
  have y0 : (0 : ℝ) < y := by exact_mod_cast pos
  have e : log ((y * 2 ^ (63 - n) : ℕ) : ℝ) = log y + (63 - n : ℝ) * log 2 := by
    push_cast
    rw [log_mul y0.ne' (by positivity), log_pow, Nat.cast_sub (by omega)]
    norm_num
  rw [e] at a b
  have top : log y ≤ k * log 2 := by
    rw [← log_pow]
    exact log_le_log y0 (by exact_mod_cast below)
  have two := log_two_gt_d9
  have two' := log_two_lt_d9
  have fits : n * 2 ^ 48 + r ≤ k * 2 ^ 48 := by
    have : ((n * 2 ^ 48 + r : ℕ) : ℝ) * log 2 ≤ (k * 2 ^ 48 : ℕ) * log 2 := by push_cast at a ⊢; linarith
    exact_mod_cast le_of_mul_le_mul_right this (by linarith)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le fits
  have hd' : (k : ℝ) * 2 ^ 48 = n * 2 ^ 48 + r + d := by exact_mod_cast hd
  rw [hd, Nat.add_sub_cancel_left]
  have under : ((195103586505167 * d / 2 ^ 48 : ℕ) : ℝ) * 2 ^ 48 ≤ 195103586505167 * d := by
    exact_mod_cast Nat.div_mul_le_self (195103586505167 * d) (2 ^ 48)
  have over : (195103586505167 : ℝ) * d ≤ ((195103586505167 * d / 2 ^ 48 : ℕ) + 1) * 2 ^ 48 := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 48)).1 (Nat.lt_succ_self (195103586505167 * d / 2 ^ 48))).le
  generalize 195103586505167 * d / 2 ^ 48 = v at *
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have kl : (k : ℝ) * log 2 * 2 ^ 48 = (n * 2 ^ 48 + r + d) * log 2 := by rw [← hd']; ring
  have dl := mul_le_mul_of_nonneg_left two.le d0
  have dh := mul_le_mul_of_nonneg_left two'.le d0
  push_cast at a b
  generalize (k : ℝ) * log 2 = K at *
  rw [abs_le]
  constructor <;> nlinarith

/-- Rounding to 24 bits moves a number by at most 2^-24 of it. -/
theorem round_near (y : ℕ) : 2 ^ 24 * roundTo24Bits y ≤ (2 ^ 24 + 1) * y ∧ (2 ^ 24 - 1) * y ≤ 2 ^ 24 * roundTo24Bits y := by
  unfold roundTo24Bits
  dsimp only
  by_cases small : bitLength y ≤ 24
  · rw [Nat.sub_eq_zero_of_le small]
    simp only [pow_zero, Nat.mod_one, Nat.div_one, mul_one]
    split <;> omega
  have pos : 0 < y := Nat.pos_of_ne_zero fun h => small (by simp [h, bitLength])
  have l := (bitLength_spec pos).1
  rw [show bitLength y - 1 = 23 + (bitLength y - 24) by omega, pow_add] at l
  have u := Nat.two_pow_pos (bitLength y - 24)
  generalize 2 ^ (bitLength y - 24) = unit at *
  have := Nat.div_add_mod' y unit
  have := Nat.mod_lt y u
  rw [add_mul]
  generalize y / unit * unit = whole at *
  split <;> omega

theorem round_le {y top j : ℕ} (le : y ≤ top) (short : y < 2 ^ (24 + j)) (even : 2 ^ j ∣ top) : roundTo24Bits y ≤ top := by
  unfold roundTo24Bits
  dsimp only
  have := bitLength_le short
  have dvd : 2 ^ (bitLength y - 24) ∣ top := (Nat.pow_dvd_pow 2 (by omega)).trans even
  have u := Nat.two_pow_pos (bitLength y - 24)
  generalize 2 ^ (bitLength y - 24) = unit at *
  obtain ⟨q, rfl⟩ := dvd
  split
  · have e := Nat.div_add_mod' y unit
    have : y / unit * unit < q * unit := by rw [mul_comm q]; omega
    rw [mul_comm unit]
    exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right this)
  · exact (Nat.div_mul_le_self _ _).trans le

end FlashProve.NoiseTable
