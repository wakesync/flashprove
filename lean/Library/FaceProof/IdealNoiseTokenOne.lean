-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseTokenOne.lean: the weight of a gap, and its sum over one number of the source while the others are fixed.
-/
import Face.IdealNoise
import FaceProof.IdealNoiseTokenSums

set_option autoImplicit false

namespace FlashProve.IdealNoise
open Finset

/-- The weight of a gap: r to the clipped gap in whole units, times s if the gap is above the clip. -/
noncomputable def weight (unit : ℤ) (clip : ℕ) (r s : ℝ) (gap : ℤ) : ℝ :=
  r ^ (min gap (unit * clip) / unit).toNat * if gap > unit * clip then s else 1

/-- The weight of the gap max 0 e is at most a sum of steps in d, the whole units of e. -/
theorem weight_le {unit : ℤ} (pos : 0 < unit) (clip : ℕ) {r s : ℝ} (r0 : 0 ≤ r) (s0 : 0 ≤ s) (s1 : s ≤ 1) (e : ℤ) :
    weight unit clip r s (max 0 e) ≤
      ∑ j ∈ range clip, (r ^ j - r ^ (j + 1)) * (if (e / unit).toNat ≤ j then 1 else 0) +
        r ^ clip * (if (e / unit).toNat ≤ clip then 1 else 0) + s * r ^ clip := by
  rw [steps]
  have top : 0 ≤ unit * (clip : ℤ) := by positivity
  have cancel : unit * (clip : ℤ) / unit = clip := Int.mul_ediv_cancel_left _ pos.ne'
  have rc : 0 ≤ r ^ clip := pow_nonneg r0 _
  have src : 0 ≤ s * r ^ clip := mul_nonneg s0 rc
  unfold weight
  rcases lt_or_ge e 0 with neg | nonneg
  · have z : e / unit < 0 := Int.ediv_neg_of_neg_of_pos neg pos
    have d : (e / unit).toNat = 0 := by omega
    have m : max 0 e = 0 := by omega
    rw [m, d, min_eq_left top, if_neg (by omega)]
    simp
    linarith
  · have m : max 0 e = e := by omega
    have z0 : 0 ≤ e / unit := Int.ediv_nonneg nonneg pos.le
    rw [m]
    rcases le_or_gt e (unit * clip) with under | over
    · have z1 : e / unit ≤ clip := cancel ▸ Int.ediv_le_ediv pos under
      have d : (e / unit).toNat ≤ clip := by omega
      rw [min_eq_left under, if_neg (by omega), if_pos d, if_pos d]
      linarith
    · have z1 : (clip : ℤ) ≤ e / unit := cancel ▸ Int.ediv_le_ediv pos over.le
      rw [min_eq_right over.le, if_pos over, cancel, Int.toNat_natCast]
      by_cases d : (e / unit).toNat ≤ clip
      · have same : (e / unit).toNat = clip := by omega
        rw [if_pos d, if_pos d, same]
        linarith
      · rw [if_neg d, if_neg d]
        linarith

theorem factor_le {bits t : ℕ} (low : 16 ≤ bits) {tilt : ℝ} (warm : 256 < tilt * t) (clip : ℕ) :
    Real.exp (1 / 192 + 1 / (128 * t)) * Real.exp (256 / (t * 2 ^ bits)) *
      ((1 - Real.exp (-(tilt / 2 ^ bits))) * ∑ j ∈ range clip, (Real.exp (-(tilt / 2 ^ bits)) * Real.exp (256 / (t * 2 ^ bits))) ^ j +
        (Real.exp (-(tilt / 2 ^ bits)) * Real.exp (256 / (t * 2 ^ bits))) ^ clip) ≤ tokenFactor t tilt := by
  have t0 : (0 : ℝ) < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · norm_num at warm
    · exact_mod_cast h
  have B0 : (0 : ℝ) < 2 ^ bits := by positivity
  have B16 : (2 : ℝ) ^ 16 ≤ 2 ^ bits := pow_le_pow_right₀ (by norm_num) low
  have eq : tilt / 2 ^ bits / (tilt / 2 ^ bits - 256 / ((t : ℝ) * 2 ^ bits)) = tilt * t / (tilt * t - 256) := by
    have : tilt * t - 256 ≠ 0 := by linarith
    have e : tilt / 2 ^ bits - 256 / ((t : ℝ) * 2 ^ bits) = (tilt * t - 256) / (t * 2 ^ bits) := by field_simp
    rw [e]
    field_simp
  have b0 : 0 < tilt / 2 ^ bits - 256 / ((t : ℝ) * 2 ^ bits) := by
    have e : tilt / 2 ^ bits - 256 / ((t : ℝ) * 2 ^ bits) = (tilt * t - 256) / (t * 2 ^ bits) := by field_simp
    rw [e]
    exact div_pos (by linarith) (by positivity)
  have small : 256 / ((t : ℝ) * 2 ^ bits) ≤ 1 / (128 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h0 : 0 < 256 / ((t : ℝ) * 2 ^ bits) := by positivity
  generalize tilt / 2 ^ bits = a at *
  generalize 256 / ((t : ℝ) * 2 ^ bits) = h at *
  have x : Real.exp (-a) * Real.exp h = Real.exp (-(a - h)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [x]
  have x1 : Real.exp (-(a - h)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have r1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have rx : Real.exp (-a) ≤ Real.exp (-(a - h)) := Real.exp_le_exp.2 (by linarith)
  have phi := phi_le rx (Real.exp_pos _).le x1 clip
  have ratio : (1 - Real.exp (-a)) / (1 - Real.exp (-(a - h))) ≤ a / (a - h) := by
    rw [div_le_iff₀ (by linarith)]
    exact one_sub_exp_le_ratio b0 (by linarith)
  have E : Real.exp (1 / 192 + 1 / (128 * t)) * Real.exp h ≤ Real.exp (1 / 192 + 1 / (64 * t)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (1 : ℝ) / (64 * t) = 1 / (128 * t) + 1 / (128 * t) := by field_simp; norm_num
    linarith
  unfold tokenFactor
  rw [← eq]
  refine mul_le_mul E (phi.trans ratio) ?_ (Real.exp_pos _).le
  exact add_nonneg (mul_nonneg (by linarith) (sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _)) (pow_nonneg (Real.exp_pos _).le _)

/-- One number: the other entries of the row are fixed, and G is the word's gap at noise 0. -/
theorem one_number {ι : Type} [Fintype ι] (size : (Fintype.card ι : ℝ) = 2 ^ 32) (ν : ι → ℕ) {bits t : ℕ} (low : 16 ≤ bits)
    (tail : ∀ (k : ℤ) (g : ℕ), (#{a : ι | k - g ≤ (ν a : ℤ)} : ℝ) ≤
      Real.exp (1 / 192 + 1 / (128 * t)) * Real.exp (256 * g / (t * 2 ^ bits)) * (#{a : ι | k ≤ (ν a : ℤ)} + 2) + 2)
    {unit : ℤ} (pos : 0 < unit) (clip : ℕ) {tilt s : ℝ} (warm : 256 < tilt * t) (s0 : 0 ≤ s) (s1 : s ≤ 1) (G : ℤ) :
    ∑ a : ι, weight unit clip (Real.exp (-(tilt / 2 ^ bits))) s (max 0 (G - unit * (ν a : ℕ))) ≤
      tokenFactor t tilt * #{a : ι | max 0 (G - unit * (ν a : ℕ)) = 0} +
        tokenRest t (clip / 2 ^ bits) tilt s * 2 ^ 32 := by
  have t1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · norm_num at warm
    · exact h
  have t0 : (0 : ℝ) < t := by exact_mod_cast t1
  have tilt0 : 0 < tilt := by
    by_contra h
    have : tilt * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) t0.le
    linarith
  have factor := factor_le low warm clip
  have power : Real.exp (-(tilt / 2 ^ bits)) ^ clip = Real.exp (-(tilt * (clip / 2 ^ bits))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have r0 : 0 < Real.exp (-(tilt / 2 ^ bits)) := Real.exp_pos _
  have r1 : Real.exp (-(tilt / 2 ^ bits)) ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 < tilt / 2 ^ bits := by positivity
                                                                           linarith)
  have count : ∀ j : ℕ, (#{a : ι | ((G - unit * (ν a : ℕ)) / unit).toNat ≤ j} : ℝ) ≤
      Real.exp (1 / 192 + 1 / (128 * t)) * (#{a : ι | max 0 (G - unit * (ν a : ℕ)) = 0} + 2) *
        Real.exp (256 / (t * 2 ^ bits)) ^ (j + 1) + 2 := by
    intro j
    have h := tail (G / unit + 1) (j + 1)
    have same : #{a : ι | ((G - unit * (ν a : ℕ)) / unit).toNat ≤ j} =
        #{a : ι | G / unit + 1 - ((j + 1 : ℕ) : ℤ) ≤ (ν a : ℤ)} := by
      congr 1
      refine filter_congr fun a _ => ?_
      rw [sub_eq_add_neg G, ← mul_neg, Int.add_mul_ediv_left _ _ pos.ne', Int.toNat_le]
      push_cast
      constructor <;> intro <;> linarith
    have fewer : #{a : ι | G / unit + 1 ≤ (ν a : ℤ)} ≤
        #{a : ι | max 0 (G - unit * (ν a : ℕ)) = 0} := by
      refine card_le_card fun a => ?_
      simp only [mem_filter, mem_univ, true_and]
      intro above
      have h1 : G < (G / unit + 1) * unit := Int.lt_ediv_add_one_mul_self G pos
      have h2 : (G / unit + 1) * unit ≤ (ν a : ℤ) * unit := mul_le_mul_of_nonneg_right above pos.le
      exact max_eq_left (by linarith)
    have fewer' : (#{a : ι | G / unit + 1 ≤ (ν a : ℤ)} : ℝ) ≤
        #{a : ι | max 0 (G - unit * (ν a : ℕ)) = 0} := by exact_mod_cast fewer
    have e : Real.exp (256 * ((j + 1 : ℕ) : ℝ) / (t * 2 ^ bits)) = Real.exp (256 / (t * 2 ^ bits)) ^ (j + 1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [same]
    rw [e] at h
    refine h.trans ?_
    have p : 0 < Real.exp (1 / 192 + 1 / (128 * (t : ℝ))) * Real.exp (256 / (t * 2 ^ bits)) ^ (j + 1) := by positivity
    nlinarith
  generalize Real.exp (-(tilt / 2 ^ bits)) = r at *
  generalize Real.exp (256 / ((t : ℝ) * 2 ^ bits)) = A at *
  generalize Real.exp (1 / 192 + 1 / (128 * (t : ℝ))) = E at *
  generalize hK : (#{a : ι | max 0 (G - unit * (ν a : ℕ)) = 0} : ℝ) = K at *
  have K0 : 0 ≤ K := by rw [← hK]; positivity
  calc ∑ a : ι, weight unit clip r s (max 0 (G - unit * (ν a : ℕ)))
      ≤ ∑ a : ι, (∑ j ∈ range clip, (r ^ j - r ^ (j + 1)) *
            (if ((G - unit * (ν a : ℕ)) / unit).toNat ≤ j then 1 else 0) +
          r ^ clip * (if ((G - unit * (ν a : ℕ)) / unit).toNat ≤ clip then 1 else 0) + s * r ^ clip) :=
        sum_le_sum fun a _ => weight_le pos clip r0.le s0 s1 _
    _ = ∑ j ∈ range clip, (r ^ j - r ^ (j + 1)) * #{a : ι | ((G - unit * (ν a : ℕ)) / unit).toNat ≤ j} +
          r ^ clip * #{a : ι | ((G - unit * (ν a : ℕ)) / unit).toNat ≤ clip} + s * r ^ clip * 2 ^ 32 := by
        rw [sum_add_distrib, sum_add_distrib, sum_comm]
        simp only [← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul, size]
        ring
    _ ≤ ∑ j ∈ range clip, (r ^ j - r ^ (j + 1)) * (E * (K + 2) * A ^ (j + 1) + 2) +
          r ^ clip * (E * (K + 2) * A ^ (clip + 1) + 2) + s * r ^ clip * 2 ^ 32 := by
        refine add_le_add (add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (count j) ?_)
          (mul_le_mul_of_nonneg_left (count clip) (pow_nonneg r0.le _))) le_rfl
        have : r ^ (j + 1) ≤ r ^ j := pow_le_pow_of_le_one r0.le r1 (Nat.le_succ j)
        linarith
    _ = E * A * ((1 - r) * ∑ j ∈ range clip, (r * A) ^ j + (r * A) ^ clip) * (K + 2) + 2 + s * r ^ clip * 2 ^ 32 := by
        rw [abel_total]
        ring
    _ ≤ tokenFactor t tilt * (K + 2) + 2 + s * r ^ clip * 2 ^ 32 := by
        have := mul_le_mul_of_nonneg_right factor (by linarith : 0 ≤ K + 2)
        linarith
    _ = tokenFactor t tilt * K + tokenRest t (clip / 2 ^ bits) tilt s * 2 ^ 32 := by
        unfold tokenRest
        rw [power]
        ring

end FlashProve.IdealNoise
