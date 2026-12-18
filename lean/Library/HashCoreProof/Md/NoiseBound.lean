-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Md/NoiseBound.lean: the noise is bounded: TG ≤ guTop (the binary logarithm rises with its argument, so gu is at most its value at the end of each of its
two cases; definitions in HashCore/Md/Noise.lean). guTop is 24.96 in units of 2^48.
-/
import HashCore.Md.Noise
import Mathlib.Tactic

namespace HashCore.Md

theorem blogBits_ge : ∀ n w f, f * 2 ^ n ≤ blogBits n w f
  | 0, _, _ => by simp [blogBits]
  | n + 1, w, f => by
    have h := blogBits_ge n (w ^ 2 / 2 ^ (63 + w ^ 2 / 2 ^ 127)) (2 * f + w ^ 2 / 2 ^ 127)
    simp only [blogBits]
    refine Nat.le_trans ?_ h
    have p : f * 2 ^ (n + 1) = 2 * f * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n), ← Nat.mul_assoc, Nat.mul_comm f]
    rw [p]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- The square of a word, divided as blogBits divides it, is a word, with a bit of 0 or 1. -/
theorem blog_step {w : Nat} (h : w < 2 ^ 64) :
    w ^ 2 / 2 ^ 127 ≤ 1 ∧ w ^ 2 / 2 ^ (63 + w ^ 2 / 2 ^ 127) < 2 ^ 64 := by
  have sq : w ^ 2 < 2 ^ 128 := by
    have := Nat.pow_lt_pow_left h (n := 2) (by omega)
    simpa using this
  have b1 : w ^ 2 / 2 ^ 127 ≤ 1 := by
    have : w ^ 2 / 2 ^ 127 < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  refine ⟨b1, ?_⟩
  rcases Nat.lt_or_ge (w ^ 2) (2 ^ 127) with s | s
  · have : w ^ 2 / 2 ^ 127 = 0 := Nat.div_eq_of_lt s
    rw [this]
    exact Nat.div_lt_of_lt_mul (by omega)
  · have : w ^ 2 / 2 ^ 127 = 1 := by
      have : 1 ≤ w ^ 2 / 2 ^ 127 := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      omega
    rw [this]
    exact Nat.div_lt_of_lt_mul (by omega)

theorem blogBits_lt : ∀ n w f, w < 2 ^ 64 → blogBits n w f < (f + 1) * 2 ^ n
  | 0, _, _, _ => by simp [blogBits]
  | n + 1, w, f, h => by
    obtain ⟨b1, w1⟩ := blog_step h
    have r := blogBits_lt n _ (2 * f + w ^ 2 / 2 ^ 127) w1
    simp only [blogBits]
    refine Nat.lt_of_lt_of_le r ?_
    have p : (f + 1) * 2 ^ (n + 1) = (2 * f + 2) * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n), ← Nat.mul_assoc, Nat.add_mul, Nat.mul_comm f]
    rw [p]
    exact Nat.mul_le_mul_right _ (by omega)

theorem blogBits_mono : ∀ n w w' f f', w ≤ w' → w' < 2 ^ 64 → f ≤ f' →
    blogBits n w f ≤ blogBits n w' f'
  | 0, _, _, _, _, _, _, h => by simpa [blogBits] using h
  | n + 1, w, w', f, f', hw, h', hf => by
    have h : w < 2 ^ 64 := Nat.lt_of_le_of_lt hw h'
    obtain ⟨b1, w1⟩ := blog_step h
    obtain ⟨b1', w1'⟩ := blog_step h'
    have sq : w ^ 2 ≤ w' ^ 2 := Nat.pow_le_pow_left hw 2
    have bb : w ^ 2 / 2 ^ 127 ≤ w' ^ 2 / 2 ^ 127 := Nat.div_le_div_right sq
    simp only [blogBits]
    rcases Nat.lt_or_ge (w ^ 2 / 2 ^ 127) (w' ^ 2 / 2 ^ 127) with lt | ge
    · have e0 : w ^ 2 / 2 ^ 127 = 0 := by omega
      have e1 : w' ^ 2 / 2 ^ 127 = 1 := by omega
      have up := blogBits_lt n _ (2 * f + w ^ 2 / 2 ^ 127) w1
      have lo := blogBits_ge n (w' ^ 2 / 2 ^ (63 + w' ^ 2 / 2 ^ 127)) (2 * f' + w' ^ 2 / 2 ^ 127)
      rw [e0] at up
      rw [e1] at lo
      have : (2 * f + 0 + 1) * 2 ^ n ≤ (2 * f' + 1) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [e0, e1]
      rw [e1] at w1'
      omega
    · have e : w ^ 2 / 2 ^ 127 = w' ^ 2 / 2 ^ 127 := by omega
      rw [← e]
      exact blogBits_mono n _ _ _ _ (Nat.div_le_div_right sq) (by rw [e]; exact w1') (by omega)

theorem blog_zero : blog 0 = 0 := by decide +kernel

theorem blog_eq {a : Nat} (h : a ≠ 0) :
    blog a = a.log2 * 2 ^ 48 + blogBits 48 (a * 2 ^ (63 - a.log2)) 0 := by
  simp [blog, bitlength, h]

/-- The word that blog starts from, for a below 2^64. -/
theorem word_lt {a : Nat} (h : a ≠ 0) (h' : a < 2 ^ 64) : a * 2 ^ (63 - a.log2) < 2 ^ 64 := by
  have n : a.log2 < 64 := (Nat.log2_lt h).2 h'
  have e : 2 ^ 64 = 2 ^ (a.log2 + 1) * 2 ^ (63 - a.log2) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [e]
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)

theorem blog_mono {a b : Nat} (ab : a ≤ b) (hb : b < 2 ^ 64) : blog a ≤ blog b := by
  rcases Nat.eq_zero_or_pos a with rfl | pa
  · rw [blog_zero]; exact Nat.zero_le _
  have a0 : a ≠ 0 := by omega
  have b0 : b ≠ 0 := by omega
  rw [blog_eq a0, blog_eq b0]
  have ha : a < 2 ^ 64 := Nat.lt_of_le_of_lt ab hb
  have nn : a.log2 ≤ b.log2 := (Nat.le_log2 b0).2 (Nat.le_trans (Nat.log2_self_le a0) ab)
  rcases Nat.lt_or_ge a.log2 b.log2 with lt | ge
  · have up := blogBits_lt 48 _ 0 (word_lt a0 ha)
    have : (a.log2 + 1) * 2 ^ 48 ≤ b.log2 * 2 ^ 48 := Nat.mul_le_mul_right _ lt
    rw [Nat.add_mul] at this
    omega
  · have e : a.log2 = b.log2 := by omega
    rw [e]
    have wb := word_lt b0 hb
    exact Nat.add_le_add_left (blogBits_mono 48 _ _ 0 0
      (by exact Nat.mul_le_mul_right _ ab) wb (Nat.le_refl _)) _

theorem ln2_mono {a b : Nat} (ab : a ≤ b) : ln2 a ≤ ln2 b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ ab)

/-- The largest value of gu. -/
def guTop : Nat := ln2 (60 * 2 ^ 48 - blog (2 ^ 24 - 1))

theorem gu_le (x : Nat) : gu x ≤ guTop := by
  unfold gu
  simp only []
  generalize hu : max (r24 (r24 x * (2 ^ 24 - 1))) (2 ^ 24 - 1) = u
  have lo : 2 ^ 24 - 1 ≤ u := by rw [← hu]; exact Nat.le_max_right _ _
  split
  · rename_i small
    exact ln2_mono (Nat.sub_le_sub_left (blog_mono lo (by omega)) _)
  · rename_i big
    have hc : (2 ^ 55 - 2 ^ 39 : Nat) < 2 ^ 64 := by decide
    have s1 : blog (2 ^ 55 - u) ≤ blog (2 ^ 55 - 2 ^ 39) :=
      blog_mono (by omega) hc
    have s2 : ln2 (55 * 2 ^ 48 - blog (2 ^ 55 - 2 ^ 39)) ≤ ln2 (55 * 2 ^ 48 - blog (2 ^ 55 - u)) :=
      ln2_mono (Nat.sub_le_sub_left s1 _)
    have top : ln2 (55 * 2 ^ 48 - blog (2 ^ 55 - u)) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (ln2_mono (Nat.sub_le _ _)) (by decide +kernel)
    have s3 := blog_mono s2 top
    have s4 := ln2_mono (Nat.sub_le_sub_left s3 (53 * 2 ^ 48))
    refine Nat.le_trans s4 ?_
    decide +kernel

theorem TG_le (slot : Nat) : TG slot ≤ guTop := by
  unfold TG
  split
  · split
    · rename_i a b _
      have := gu_le a
      have := gu_le b
      omega
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end HashCore.Md
