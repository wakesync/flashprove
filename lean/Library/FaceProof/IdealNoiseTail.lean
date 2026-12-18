-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseTail.lean: the tail of the table's noise over all 32-bit numbers. Lowering a threshold by g units multiplies the count by at most e^(g / T) and a small factor.
-/
import FaceProof.IdealNoiseFold
import FaceProof.IdealNoiseGumbel

set_option autoImplicit false

namespace FlashProve.IdealNoise
open Finset

/-- The noise of the number w at the temperature t / 256, in units of 2^-bits. -/
def noiseAt (bits t w : ℕ) : ℕ := noiseOfNumber bits w * t / 256

/-- The distance of the noise at a temperature from that temperature times the Gumbel value, in nats. -/
noncomputable def tableError (bits t : ℕ) : ℝ := (t : ℝ) / 256 * (1 / 2 ^ 9 + 1 / 2 ^ bits) + 1 / 2 ^ bits

theorem unitInterval (w : ℕ) : (0 : ℝ) < (max (fold w) 1 : ℕ) / 2 ^ 31 ∧ ((max (fold w) 1 : ℕ) : ℝ) / 2 ^ 31 < 1 := by
  have h := fold_lt w
  have x1 : (1 : ℝ) ≤ (max (fold w) 1 : ℕ) := by exact_mod_cast le_max_right (fold w) 1
  have xh : ((max (fold w) 1 : ℕ) : ℝ) < 2 ^ 31 := by exact_mod_cast (by omega : max (fold w) 1 < 2 ^ 31)
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; exact xh⟩

/-- The numbers whose noise is at least j are few. -/
theorem upper_count {bits t : ℕ} (high : bits ≤ 48) (warm : 1 ≤ t) (j : ℤ) :
    (#{w : Fin (2 ^ 32) | j ≤ (noiseAt bits t w : ℤ)} : ℝ) ≤
      1 / (1 - 1 / 1090) * (2 ^ 32 * idealTail (t / 256) (j / 2 ^ bits - tableError bits t)) + 2 := by
  have T0 : (0 : ℝ) < t / 256 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast warm
    positivity
  have B0 : (0 : ℝ) < 2 ^ bits := by positivity
  have E0 : 0 ≤ tableError bits t := by unfold tableError; positivity
  set S := idealTail (t / 256) (j / 2 ^ bits - tableError bits t) with hS
  have S0 : 0 < S := idealTail_pos _ _
  obtain ⟨L, hL⟩ : ∃ L : ℕ, #{w : Fin (2 ^ 32) | j ≤ (noiseAt bits t w : ℤ)} = L := ⟨_, rfl⟩
  rw [hL]
  rcases le_or_gt ((j : ℝ) / 2 ^ bits) ((t : ℝ) / 256 * (3 / 2)) with small | large
  · have low : 1 - 1 / 1090 ≤ S := idealTail_low T0 (by linarith)
    have all : (L : ℝ) ≤ 2 ^ 32 := by
      have := card_filter_le (univ : Finset (Fin (2 ^ 32))) (fun w => j ≤ (noiseAt bits t w : ℤ))
      rw [card_univ, Fintype.card_fin, hL] at this
      exact_mod_cast this
    have : (2 : ℝ) ^ 32 ≤ 1 / (1 - 1 / 1090) * (2 ^ 32 * S) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by norm_num)]
      nlinarith
    linarith
  · have sub : (univ.filter fun w : Fin (2 ^ 32) => j ≤ (noiseAt bits t w : ℤ)) ⊆ univ.filter fun w : Fin (2 ^ 32) => fold w ≤ ⌊2 ^ 31 * S⌋₊ := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      have hw' : (j : ℝ) ≤ (noiseAt bits t w : ℕ) := by exact_mod_cast hw
      have hv : (j : ℝ) / 2 ^ bits ≤ (noiseAt bits t w : ℕ) / 2 ^ bits := div_le_div_of_nonneg_right hw' B0.le
      have table := noiseAtTemperature_isGumbel bits t w high
      dsimp only at table
      obtain ⟨u0, u1⟩ := unitInterval w
      split at table
      · obtain ⟨_, n2⟩ := abs_le.1 table
        have z : (j : ℝ) / 2 ^ bits - tableError bits t ≤ t / 256 * gumbelValue ((max (fold w) 1 : ℕ) / 2 ^ 31) := by
          unfold tableError
          unfold noiseAt at hv
          linarith
        have le := (le_gumbel_iff T0 u0 u1).1 z
        rw [← hS, div_le_iff₀ (by positivity)] at le
        apply Nat.le_floor
        have : ((fold w : ℕ) : ℝ) ≤ (max (fold w) 1 : ℕ) := by exact_mod_cast le_max_left _ _
        linarith
      · unfold noiseAt at hv
        linarith
    have c1 := (card_le_card sub).trans (card_fold_le _)
    rw [hL] at c1
    have c2 : (L : ℝ) ≤ 2 * ((⌊2 ^ 31 * S⌋₊ : ℝ) + 1) := by exact_mod_cast c1
    have fl : ((⌊2 ^ 31 * S⌋₊ : ℕ) : ℝ) ≤ 2 ^ 31 * S := Nat.floor_le (by positivity)
    have : (2 : ℝ) ^ 32 * S ≤ 1 / (1 - 1 / 1090) * (2 ^ 32 * S) := by
      have : (1 : ℝ) ≤ 1 / (1 - 1 / 1090) := by norm_num
      have p : (0 : ℝ) ≤ 2 ^ 32 * S := by positivity
      exact le_mul_of_one_le_left p this
    clear sub hL
    linarith

/-- The numbers whose noise is at least j are many. -/
theorem lower_count {bits t : ℕ} (high : bits ≤ 48) (warm : 1 ≤ t) (j : ℤ) :
    2 ^ 32 * idealTail (t / 256) (j / 2 ^ bits + tableError bits t) ≤
      1 / (1 - 1 / 2 ^ 12) * ((#{w : Fin (2 ^ 32) | j ≤ (noiseAt bits t w : ℤ)} : ℝ) + 2) := by
  have T0 : (0 : ℝ) < t / 256 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast warm
    positivity
  have B0 : (0 : ℝ) < 2 ^ bits := by positivity
  set S := idealTail (t / 256) (j / 2 ^ bits + tableError bits t) with hS
  have S0 : 0 < S := idealTail_pos _ _
  have S1 : S < 1 := idealTail_lt_one _ _
  obtain ⟨L, hL⟩ : ∃ L : ℕ, #{w : Fin (2 ^ 32) | j ≤ (noiseAt bits t w : ℤ)} = L := ⟨_, rfl⟩
  rw [hL]
  set K : ℝ := (L : ℝ) with hK
  have K0 : 0 ≤ K := Nat.cast_nonneg _
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by norm_num)]
  rcases lt_or_ge (2 ^ 31 * S) 1 with tiny | one
  · nlinarith
  · set m := min ⌊2 ^ 31 * S⌋₊ (2 ^ 31 - 2 ^ 19) with hm
    have sub : (univ.filter fun w : Fin (2 ^ 32) => fold w ≤ m) ⊆ univ.filter fun w : Fin (2 ^ 32) => j ≤ (noiseAt bits t w : ℤ) := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      have good : fold w ≤ 2 ^ 31 - 2 ^ 19 := hw.trans (min_le_right _ _)
      have fl : ((fold w : ℕ) : ℝ) ≤ 2 ^ 31 * S :=
        le_trans (by exact_mod_cast hw.trans (min_le_left _ _)) (Nat.floor_le (by positivity))
      have mx : ((max (fold w) 1 : ℕ) : ℝ) ≤ 2 ^ 31 * S := by
        rw [Nat.cast_max]; exact max_le fl (by simpa using one)
      have table := noiseAtTemperature_isGumbel bits t w high
      dsimp only at table
      rw [if_pos good] at table
      obtain ⟨u0, u1⟩ := unitInterval w
      obtain ⟨n1, _⟩ := abs_le.1 table
      have le : ((max (fold w) 1 : ℕ) : ℝ) / 2 ^ 31 ≤ S := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have z := (le_gumbel_iff T0 u0 u1).2 le
      have hv : (j : ℝ) / 2 ^ bits ≤ (noiseAt bits t w : ℕ) / 2 ^ bits := by
        unfold tableError at z
        unfold noiseAt
        linarith
      have hw' : (j : ℝ) ≤ (noiseAt bits t w : ℕ) := (div_le_div_iff_of_pos_right B0).1 hv
      exact_mod_cast hw'
    have c1 := (le_card_fold (m := m) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))).trans (card_le_card sub)
    rw [hL] at c1
    have c2 : 2 * ((m : ℝ) + 1) ≤ K := by rw [hK]; exact_mod_cast c1
    rcases le_total ⌊2 ^ 31 * S⌋₊ (2 ^ 31 - 2 ^ 19) with a | a
    · have : m = ⌊2 ^ 31 * S⌋₊ := min_eq_left a
      have lt : 2 ^ 31 * S < (m : ℝ) + 1 := by rw [this]; exact Nat.lt_floor_add_one _
      nlinarith
    · have : m = 2 ^ 31 - 2 ^ 19 := min_eq_right a
      have e : (m : ℝ) = 2 ^ 31 - 2 ^ 19 := by rw [this]; norm_num
      rw [e] at c2
      nlinarith

theorem tail {bits t : ℕ} (low : 16 ≤ bits) (high : bits ≤ 48) (warm : 1 ≤ t) (k : ℤ) (g : ℕ) :
    (#{w : Fin (2 ^ 32) | k - g ≤ (noiseAt bits t w : ℤ)} : ℝ) ≤
      Real.exp (1 / 192 + 1 / (128 * t)) * Real.exp (256 * g / (t * 2 ^ bits)) *
        (#{w : Fin (2 ^ 32) | k ≤ (noiseAt bits t w : ℤ)} + 2) + 2 := by
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast warm
  have T0 : (0 : ℝ) < t / 256 := by positivity
  have B0 : (0 : ℝ) < 2 ^ bits := by positivity
  have B16 : (2 : ℝ) ^ 16 ≤ 2 ^ bits := pow_le_pow_right₀ (by norm_num) low
  have E0 : 0 ≤ tableError bits t := by unfold tableError; positivity
  have up := upper_count high warm (k - g)
  have lo := lower_count high warm k
  have shift := idealTail_shift (T := t / 256) (d := g / 2 ^ bits + 2 * tableError bits t) (k / 2 ^ bits + tableError bits t) T0
    (by positivity)
  have same : (k : ℝ) / 2 ^ bits + tableError bits t - (g / 2 ^ bits + 2 * tableError bits t) =
      ((k - g : ℤ) : ℝ) / 2 ^ bits - tableError bits t := by
    push_cast; ring
  rw [same] at shift
  have expo : Real.exp ((g / 2 ^ bits + 2 * tableError bits t) / (t / 256)) =
      Real.exp (2 * (1 / 2 ^ 9 + 1 / 2 ^ bits) + 512 / (t * 2 ^ bits)) * Real.exp (256 * g / (t * 2 ^ bits)) := by
    rw [← Real.exp_add]; congr 1
    unfold tableError
    field_simp
    ring
  rw [expo] at shift
  have con := constant B16 t1
  obtain ⟨L, hL⟩ : ∃ L : ℕ, #{w : Fin (2 ^ 32) | k ≤ (noiseAt bits t w : ℤ)} = L := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L : ℕ, #{w : Fin (2 ^ 32) | k - g ≤ (noiseAt bits t w : ℤ)} = L := ⟨_, rfl⟩
  rw [hL] at lo ⊢
  rw [hL'] at up ⊢
  clear hL hL'
  set K : ℝ := (L : ℝ) with hK
  have K0 : 0 ≤ K := Nat.cast_nonneg _
  set S1 := idealTail (t / 256) (((k - g : ℤ) : ℝ) / 2 ^ bits - tableError bits t)
  set S2 := idealTail (t / 256) ((k : ℝ) / 2 ^ bits + tableError bits t)
  set A := Real.exp (256 * g / (t * 2 ^ bits)) with hA
  set C := Real.exp (2 * (1 / 2 ^ 9 + 1 / 2 ^ bits) + 512 / (t * 2 ^ bits))
  have A0 : 0 < A := Real.exp_pos _
  have C0 : 0 < C := Real.exp_pos _
  calc _ ≤ 1 / (1 - 1 / 1090) * (2 ^ 32 * S1) + 2 := up
    _ ≤ 1 / (1 - 1 / 1090) * (C * A * (2 ^ 32 * S2)) + 2 := by
        have : (2 : ℝ) ^ 32 * S1 ≤ C * A * (2 ^ 32 * S2) := by nlinarith
        have p : (0 : ℝ) ≤ 1 / (1 - 1 / 1090) := by norm_num
        linarith [mul_le_mul_of_nonneg_left this p]
    _ ≤ 1 / (1 - 1 / 1090) * (C * A * (1 / (1 - 1 / 2 ^ 12) * (K + 2))) + 2 := by
        have p : (0 : ℝ) ≤ 1 / (1 - 1 / 1090) * (C * A) := by positivity
        have := mul_le_mul_of_nonneg_left lo p
        linarith
    _ = (1 / (1 - 1 / 1090) * (1 / (1 - 1 / 2 ^ 12)) * C) * A * (K + 2) + 2 := by ring
    _ ≤ _ := by
        have p : (0 : ℝ) ≤ A * (K + 2) := by positivity
        have := mul_le_mul_of_nonneg_right con p
        linarith

end FlashProve.IdealNoise
