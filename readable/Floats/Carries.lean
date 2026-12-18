-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Integer polynomials with short coefficients, and their carries. -/
import Floats.CloseTwins
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Readable.Direct
open Finset Polynomial
/-- The coefficients are at most B, and 0 from D on. -/
def CarryCapped (D : ℕ) (B : ℤ) (P : ℤ[X]) : Prop := ∀ j, |P.coeff j| ≤ if j < D then B else 0
namespace CarryCapped
variable {D E : ℕ} {B B' : ℤ} {P Q : ℤ[X]} {α : Type}
theorem mono (h : CarryCapped D B P) (d : D ≤ E) (b : B ≤ B') (z : 0 ≤ B') : CarryCapped E B' P := fun j => (h j).trans
    (by split_ifs <;> omega)
theorem add (h : CarryCapped D B P) (g : CarryCapped D B' Q) : CarryCapped D (B + B') (P + Q) := fun j => by
  have := h j; have := g j; rw [coeff_add]; refine (abs_add_le ..).trans ?_; split_ifs at * <;> omega
theorem sub (h : CarryCapped D B P) (g : CarryCapped D B' Q) : CarryCapped D (B + B') (P - Q) := sub_eq_add_neg P Q ▸ h.add fun j => by
  simpa using g j
theorem zero : CarryCapped D 0 0 := by simp [CarryCapped]
theorem range {n} {f : ℕ → ℤ[X]} (h : ∀ i < n, CarryCapped D B (f i)) : CarryCapped D (n * B) (∑ i ∈ range n, f i) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => simpa only [sum_range_succ, Nat.cast_succ, add_one_mul] using (ih fun i m => h i (by omega)).add (h n (by omega))
theorem list {l : List α} {f : α → ℤ[X]} {b : α → ℕ} (h : ∀ a ∈ l, CarryCapped D (b a) (f a)) : CarryCapped D (l.map b).sum (l.map f).sum
    := by
  induction l with
  | nil => exact zero
  | cons a l ih => simpa using (h a (by simp)).add (ih fun a m => h a (by simp [m]))
theorem monomials (s : Finset α) (n : α → ℕ) (a : α → ℤ) (N : ℕ) (e : P = ∑ i ∈ s, X ^ n i * C (a i)) (h : ∀ i ∈ s, |a i| ≤
    B) (z : 0 ≤ B)
    (few : (∀ i ∈ s, n i < D) ∧ ∀ j < D, #{i ∈ s | j = n i} ≤ N := by decide +kernel) : CarryCapped D (N * B) P := fun j => by
  have : |P.coeff j| ≤ #{i ∈ s | j = n i} * B := by
    simp only [e, finsetSum_coeff, coeff_mul_C, coeff_X_pow, ite_mul, one_mul, zero_mul, ← sum_filter]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun i m => h i (mem_filter.1 m).1).trans_eq (nsmul_eq_mul ..))
  split
  · exact this.trans (mul_le_mul_of_nonneg_right (mod_cast few.2 j ‹_›) z)
  · rwa [filter_eq_empty_iff.2 fun i m u => by have := few.1 i m; omega, card_empty, Nat.cast_zero, zero_mul] at this
theorem degree (h : CarryCapped (D + 1) B P) : P.natDegree ≤ D := natDegree_le_iff_coeff_eq_zero.2 fun j m => by
  simpa [show ¬j < D + 1 by omega] using h j
theorem value (h : CarryCapped 55 B P) : |P.eval 256| ≤ 55 * (B * 256 ^ 55) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h.degree)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (B * 256 ^ 55) fun i m => ?_).trans_eq (by simp))
  have := h i; rw [if_pos (mem_range.1 m)] at this; rw [abs_mul, abs_pow, abs_of_pos (by decide : (0 : ℤ) < 256)]
  exact mul_le_mul this (pow_le_pow_right₀ (by decide) (mem_range.1 m).le) (by positivity) ((abs_nonneg _).trans this)
end CarryCapped
variable {x y q : ℕ} {R S : Type} [CommRing R] [CommRing S] {B : ℤ} {P : ℤ[X]}
theorem word_le (x d) : |digitAt 4 false x d| ≤ 2 ^ 32 := by
  simp only [digitAt, abs_le, Bool.false_eq_true, false_and, if_false]; omega
theorem byte_le (h : x < 2 ^ 126) {d} (m : d < 16) : |digitAt 16 true x d| ≤ 128 := by
  simp only [digitAt, abs_le, true_and, if_true, byteOffset]; split; · omega
  obtain rfl : d = 15 := by omega
  omega
theorem spell_words (h : x < 2 ^ 126) : spellAt 4 false (256 : ℤ) x = x := by
  simp only [spellAt, digitAt, sum_range_succ, range_zero, sum_empty, Bool.false_eq_true, false_and, if_false, Int.cast_id]; omega
theorem sum_bytes (n : ℤ) (k : ℕ) : ∑ d ∈ range k, 256 ^ d * (n / 2 ^ (8 * d) % 2 ^ 8) = n - 256 ^ k * (n / 2 ^ (8 * k)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, Nat.mul_succ, pow_add 2, ← Int.ediv_ediv_of_nonneg (by positivity), Int.emod_def]; ring
theorem spell_bytes (h : x < 2 ^ 126) : spellAt 16 true (256 : ℤ) x = x := by
  have : ∑ d ∈ range 16, (256 : ℤ) ^ d * (if d < 15 then 128 else 0) = byteOffset := by decide +kernel
  simp only [spellAt, digitAt, Int.cast_id, mul_sub, sum_sub_distrib, true_and, if_true, Nat.reduceDiv, one_mul, this, sum_bytes]
  unfold byteOffset; omega
theorem spell_plain (h : x < 2 ^ 126) : spellAt 16 false (256 : ℤ) x = x := by
  simp only [spellAt, digitAt, Int.cast_id, Bool.false_eq_true, false_and, if_false, Nat.reduceDiv, one_mul, add_zero, sub_zero, sum_bytes]; omega
theorem map_spellAt (φ : R →+* S) (n s X x) : φ (spellAt n s X x) = spellAt n s (φ X) x := by simp [spellAt]
theorem map_slack (φ : R →+* S) (X P q k u) : φ (slack X P q k u) = slack (φ X) (φ P) q (φ <| k ·) (φ <| u ·) := by
  simp [slack, map_spellAt, map_ofNat]
theorem abs_three {a b c A B C : ℤ} (h : |a| ≤ A) (g : |b| ≤ B) (u : |c| ≤ C) : |a * b * c| ≤ A * B * C := by
  have := (abs_nonneg _).trans h; have := (abs_nonneg _).trans g; rw [abs_mul, abs_mul]; gcongr
theorem short_word {z} (h : |z| ≤ B) : CarryCapped 55 (2 ^ 32 * B) (spellAt 4 false X x * C z) := by
  have b := (abs_nonneg _).trans h
  simpa using CarryCapped.monomials (range 4) (4 * ·) (digitAt 4 false x · * 1 * z) 1 (by simp [spellAt, sum_mul, mul_assoc])
    (fun i _ => abs_three (word_le ..) le_rfl h) (by positivity)
theorem short_words {z} (h : |z| ≤ B) : CarryCapped 55 (4 * 2 ^ 64 * B) (spellAt 4 false X x * spellAt 4 false X y * C z) := by
  have b := (abs_nonneg _).trans h
  convert CarryCapped.monomials (D := 55) (range 4 ×ˢ range 4) (fun i => 4 * i.1 + 4 * i.2) (fun i => digitAt 4 false x i.1 *
      digitAt 4 false y i.2 * z) 4
    rfl (fun i _ => abs_three (word_le ..) (word_le ..) h) (by positivity) using 1
  · ring
  · simp only [spellAt, sum_product, sum_mul_sum]; simp only [sum_mul, map_mul, eq_intCast]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem short_plain {z} (h : |z| ≤ B) : CarryCapped 55 (16 * 255 ^ 2 * B) (spellAt 16 false X x * spellAt 16 false X y * C z) := by
  have b := (abs_nonneg _).trans h
  have le x d : |digitAt 16 false x d| ≤ 255 := by simp only [digitAt, abs_le, Bool.false_eq_true, false_and, if_false]; omega
  convert CarryCapped.monomials (D := 55) (range 16 ×ˢ range 16) (fun i => i.1 + i.2) (fun i => digitAt 16 false x i.1 *
    digitAt 16 false y i.2 * z) 16 rfl (fun i _ => abs_three (le ..) (le ..) h) (by positivity) using 1
  · ring
  · simp only [spellAt, sum_product, sum_mul_sum]; simp only [sum_mul, map_mul, eq_intCast]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem short_bytes {z : ℕ → ℤ} (a : x < 2 ^ 126) (b : y < 2 ^ 126) (h : ∀ l < 4, |z l| ≤ 2 ^ 71) : CarryCapped 55 (32 * 128 ^ 2 *
    2 ^ 71)
    (spellAt 16 true X x * spellAt 16 true X y * ∑ l ∈ range 4, X ^ (8 * l) * C (z l)) := by
  convert CarryCapped.monomials (D := 55) ((range 16 ×ˢ range 16) ×ˢ range 4) (fun i => i.1.1 + i.1.2 + 8 * i.2)
    (fun i => digitAt 16 true x i.1.1 * digitAt 16 true y i.1.2 * z i.2) 32 rfl (fun i m => by
      simp only [mem_product, mem_range] at m
      exact abs_three (byte_le a m.1.1) (byte_le b m.1.2) (h _ m.2)) (by positivity) using 1
  · norm_num
  rw [spellAt, spellAt, sum_mul_sum, sum_product, sum_product, sum_mul]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_mul_sum]; simp only [map_mul, eq_intCast]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable {k u : ℕ → ℤ}
theorem short_slack (h : CarryCapped 55 B P) (hk : ∀ i < 8, |k i| ≤ 2 ^ 72) : CarryCapped 81 (B + 2 ^ 104) (slack X P q (C <| k ·) 0) := by
  have b := (abs_nonneg _).trans (h 0)
  simp only [slack, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero]
  refine (h.mono (by decide) le_rfl b).sub ?_
  convert CarryCapped.monomials (D := 81) (range 4 ×ˢ range 8) (fun i => 4 * i.1 + 9 * i.2) (fun i => digitAt 4 false q i.1 * 1 * k
      i.2) 1
    rfl (fun i m => abs_three (word_le ..) le_rfl (hk _ (mem_range.1 (mem_product.1 m).2))) (by positivity) using 1
  · norm_num
  rw [spellAt, sum_mul_sum, sum_product]; simp only [map_mul, eq_intCast]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by push_cast; ring
theorem short_carried {b} (h : CarryCapped 55 B P) (hk : ∀ i < 8, |k i| ≤ 2 ^ 72) (hu : ∀ i < 80, |u i| ≤ b) :
    CarryCapped 81 (B + 2 ^ 104 + 257 * b) (slack X P q (C <| k ·) (C <| u ·)) := by
  have z := (abs_nonneg _).trans (hu 0 (by decide))
  convert (short_slack (q := q) h hk).sub ((CarryCapped.monomials (D := 81) (range 80) id (256 * 1 * u ·) 1 rfl
    (fun i m => abs_three le_rfl le_rfl (hu _ (mem_range.1 m))) (by positivity)).sub
    (CarryCapped.monomials (D := 81) (range 80) (· + 1) u 1 rfl (fun i m => hu _ (mem_range.1 m)) z)) using 1
  · simp; ring
  · simp only [slack, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero, mul_sum, ← sum_sub_distrib, map_mul, id]
    exact congrArg _ <| sum_congr rfl fun _ _ => by rw [map_ofNat, map_one]; ring
theorem eval_slack (hq : q < 2 ^ 126) : (slack X P q (C <| k ·) (C <| u ·)).eval 256 = P.eval 256 - q * ∑ i ∈ range 8, 256 ^
    (9 * i) * k i := by
  rw [← coe_evalRingHom, map_slack]; simp [slack, spell_words hq]
/-- Nothing wraps. -/
theorem CarryCapped.zero_of {D p : ℕ} (h : CarryCapped D B P) (small : B < p) (e : P.map (Int.castRingHom (ZMod p)) = 0) : P = 0 := by
  ext j; have := h j; have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simpa using congrArg (coeff · j) e)
  split at this; exacts [Int.eq_zero_of_abs_lt_dvd d (this.trans_lt small), by simpa using this]
theorem wrapped_range (w n) : -2 ^ (w - 1) ≤ wrapped w n ∧ wrapped w n < 2 ^ w - 2 ^ (w - 1) := by
  have := Int.emod_nonneg (n + 2 ^ (w - 1)) (b := 2 ^ w) (by positivity)
  have := Int.emod_lt_of_pos (n + 2 ^ (w - 1)) (b := 2 ^ w) (by positivity)
  unfold wrapped; omega
theorem wrapped_eq {w n} (h : |n| < 2 ^ w) : wrapped (w + 1) n = n := by
  rw [abs_lt] at h; rw [wrapped, Nat.add_sub_cancel, Int.emod_eq_of_lt (by omega) (by rw [pow_succ]; omega), add_sub_cancel_right]
theorem wordOf_range (n i) : -2 ^ (73 - 1) ≤ wordOf n i ∧ wordOf n i < 2 ^ 73 - 2 ^ (73 - 1) := by
  unfold wordOf; split; exacts [by omega, wrapped_range ..]
theorem sum_wordOf {n : ℤ} (h : |n| < 2 ^ 575) : ∑ i ∈ range 8, 256 ^ (9 * i) * wordOf n i = n := by
  have : wrapped 73 (n / 2 ^ (72 * 7)) = n / 2 ^ (72 * 7) := wrapped_eq (by rw [abs_lt] at *; omega)
  simp only [sum_range_succ, range_zero, sum_empty, wordOf, this, Nat.reduceLT, if_true, if_false, lt_irrefl]; omega
/-- **The carries exist.** -/
theorem slack_zero {M : ℕ} (h : CarryCapped 55 B P) (most : B + 2 ^ 104 ≤ M) (small : M < 2 ^ 127) (hq : q < 2 ^ 126) (d : ↑q ∣
    P.eval 256) :
    let k := wordOf (P.eval 256 / q)
    slack X P q (C <| k ·) (fun i => C (wrapped ((M / 255).size + 1) (-(slack X P q (C <| k ·) 0 /ₘ (X - C 256)).coeff i))) =
        0 := by
  intro k
  have s := short_slack (q := q) (k := k) h fun i _ => abs_le.2 ((wordOf_range _ i).imp_right fun a => a.le.trans (by decide))
  have root : (slack X P q (C <| k ·) 0).IsRoot 256 := by
    have := eval_slack (P := P) (k := k) (u := 0) hq
    rw [sum_wordOf ((Int.abs_ediv_le_abs ..).trans_lt (by have := h.value; omega)), Int.mul_ediv_cancel' d, sub_self] at this
    simp only [Pi.zero_apply, map_zero] at this; exact this
  have e := mul_divByMonic_eq_iff_isRoot.2 root
  have low := natDegree_divByMonic (slack X P q (C <| k ·) 0) (monic_X_sub_C 256)
  have split u : slack X P q (C <| k ·) u = slack X P q (C <| k ·) 0 - (256 - X) * ∑ i ∈ range 80, X ^ i * u i := by simp [slack]
  rw [split]; have deg := s.degree
  generalize slack X P q (C <| k ·) 0 = S at *; generalize S /ₘ (X - C 256) = Q at *
  have all j : |S.coeff j| ≤ M := (s j).trans (by split <;> omega)
  have bound j : |255 * Q.coeff j| ≤ M := by
    have c j := abs_le.1 (e ▸ all j); simp only [sub_mul, coeff_sub, coeff_C_mul] at c
    induction j with
    | zero => have := c 0; rw [coeff_X_mul_zero] at this; rw [abs_le]; omega
    | succ j ih => have := c (j + 1); rw [coeff_X_mul] at this; rw [abs_le] at *; omega
  have : ∑ i ∈ range 80, X ^ i * C (wrapped ((M / 255).size + 1) (-Q.coeff i)) = -Q := by
    rw [(-Q).as_sum_range' 80 (by rw [natDegree_neg, low, natDegree_X_sub_C]; omega)]
    refine sum_congr rfl fun i _ => ?_
    have := abs_le.1 (bound i); have lt : ((M / 255 : ℕ) : ℤ) < 2 ^ (M / 255).size := mod_cast (M / 255).lt_size_self
    rw [wrapped_eq (by rw [abs_lt]; omega), ← C_mul_X_pow_eq_monomial, coeff_neg, mul_comm]
  rw [this, ← e, map_ofNat]; ring
end Readable.Direct
