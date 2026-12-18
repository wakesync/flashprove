-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistCkMix.lean: the checker's numbers for blocks and binomials (after Counting/Dist/Block.lean, up to 256 live sums). -/
import KL.DistCkTab
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat
open Cube2.Ck Cube2.Ck.V Counting.Cert.Dk
noncomputable section

def hRH (v kap : ℕ) (rho : List ℕ) (tn j : ℕ) : ℝ := (hG v kap rho tn (min j 256 / 2) : ℝ) / 2 ^ (48 * v)
theorem paysH {v kap tn s : ℕ} {rho : List ℕ} {θ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hκ : q ^ 2 ≤ (kap : ℝ) / 2 ^ 48 * (1 - q))
    (hθ : θ = (tn : ℝ) / 2 ^ 48) : Pays θ q (rhoF 200 256 rho) v s (hRH v kap rho tn) := by
  intro j _
  refine ⟨by unfold hRH; positivity, fun m _ _ => ?_⟩
  unfold hRH rhoF
  generalize min j 256 / 2 = i
  rw [hG_eq]
  have hr := rhG_eq kap rho i
  generalize rho.getD i 0 = r at hr ⊢
  generalize rhG kap rho i = R at hr ⊢
  have hr1 : r / 2 ^ 152 + 1 ≤ R := by rw [hr]; exact Nat.succ_le_succ (le_max_left _ _)
  have hr2 : kap < R := by rw [hr]; exact Nat.lt_succ_of_le (le_max_right _ _)
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = max R tn := ⟨_, rfl⟩
  rw [← hmu]
  have h1 : R ≤ mu := by rw [hmu]; exact le_max_left _ _
  have h2 : tn ≤ mu := by rw [hmu]; exact le_max_right _ _
  have h3 : kap < mu := lt_of_lt_of_le hr2 h1
  have hS : (0 : ℝ) < 2 ^ 48 := by positivity
  have hρ : (r : ℝ) / 2 ^ 200 ≤ (mu : ℝ) / 2 ^ 48 := by
    have a1 := div_succ_geB r (2 ^ 152) (by positivity)
    have a2 : ((r / 2 ^ 152 + 1 : ℕ) : ℝ) ≤ mu := Nat.cast_le.2 (hr1.trans h1)
    have a3 := a1.trans a2
    rw [Nat.cast_pow, Nat.cast_ofNat] at a3
    have e : (2 : ℝ) ^ 200 = 2 ^ 152 * 2 ^ 48 := by rw [← pow_add]
    rw [e, ← div_div]
    exact div_le_div_of_nonneg_right a3 hS.le
  have hw := walk_le (θ := θ) (q := q) (μ := (mu : ℝ) / 2 ^ 48) (κ := (kap : ℝ) / 2 ^ 48)
    (π := fun m => min ((r : ℝ) / 2 ^ 200) (q ^ m)) (by rw [hθ]; positivity)
    (by rw [hθ]; exact div_le_div_of_nonneg_right (Nat.cast_le.2 h2) hS.le) hq0 hq1 hκ (by positivity)
    (div_lt_div_of_pos_right (Nat.cast_lt.2 h3) hS) (fun m => le_min (by positivity) (by positivity))
    ((min_le_left _ _).trans hρ) (fun m => min_le_right _ _) v m
  refine hw.trans ?_
  obtain ⟨d, hd⟩ : ∃ d, d = mu - kap := ⟨_, rfl⟩
  rw [← hd]
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdr : (mu : ℝ) / 2 ^ 48 - (kap : ℝ) / 2 ^ 48 = (d : ℝ) / 2 ^ 48 := by
    rw [hd, Nat.cast_sub h3.le, sub_div]
  have e1 : max 1 (θ / ((mu : ℝ) / 2 ^ 48 - (kap : ℝ) / 2 ^ 48)) = ((max d tn : ℕ) : ℝ) / d := by
    rw [hdr, hθ, div_div_div_cancel_right₀ hS.ne', Nat.cast_max, ← max_div_div_right hd'.le, div_self hd'.ne']
  rw [e1]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (div_succ_geB _ d hd0) (by positivity))
  have e : (2 : ℝ) ^ (48 * v) = (2 ^ 48) ^ v := by rw [← pow_mul]
  rw [e, div_pow, Nat.cast_mul, Nat.cast_pow]
  generalize ((2 : ℝ) ^ 48) ^ v = S
  ring

theorem serQ_leH (v kap : ℕ) (rho : List ℕ) (c tn Z : ℕ) :
    serQ c (hRH v kap rho tn) ((Z : ℝ) / 2 ^ 40) ≤ (qV c (hG v kap rho tn 128) ((List.range (min c 255)).map (bG v kap rho c tn (hG v kap rho tn 128))) Z : ℝ) / 2 ^ (48 * v) := by
  rw [qV_eq]
  have hh := hor_ge Z (min c 255) (bG v kap rho c tn (hG v kap rho tn 128))
  generalize hor Z ((List.range (min c 255)).map (bG v kap rho c tn (hG v kap rho tn 128))) = H at hh ⊢
  simp only [bG_eq] at hh
  unfold serQ hRH
  generalize hG v kap rho tn = h at hh ⊢
  have hS : (0 : ℝ) < 2 ^ (48 * v) := by positivity
  generalize (2 : ℝ) ^ (48 * v) = S at hS ⊢
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (Z : ℝ) / 2 ^ 40 := ⟨_, rfl⟩
  rw [← hz] at hh ⊢
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have ht : (h 128 : ℝ) * ((1 + z) ^ c - 1) ≤ ((h 128 * ((2 ^ 40 + Z) ^ c - 2 ^ (40 * c)) / 2 ^ (40 * c) + 1 : ℕ) : ℝ) := by
    refine le_trans (le_of_eq ?_) (div_succ_geB _ _ (by positivity))
    have hle : 2 ^ (40 * c) ≤ (2 ^ 40 + Z) ^ c := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_add_right _ _) c
    rw [Nat.cast_mul, Nat.cast_sub hle, pow_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, hz]
    have hT : (0 : ℝ) < 2 ^ 40 := by positivity
    generalize (2 : ℝ) ^ 40 = T at hT
    rw [show 1 + (Z : ℝ) / T = (T + Z) / T by field_simp, div_pow]
    field_simp
  generalize h 128 * ((2 ^ 40 + Z) ^ c - 2 ^ (40 * c)) / 2 ^ (40 * c) + 1 = X at ht ⊢
  rw [show Icc 1 c = Ico 1 (c + 1) by ext x; simp only [mem_Icc, mem_Ico]; omega, sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    le_div_iff₀ hS, sum_mul, Nat.cast_add]
  have hbin : (1 + z) ^ c - 1 = ∑ i ∈ range c, (c.choose (i + 1) : ℝ) * z ^ (i + 1) := by
    rw [add_comm, add_pow, sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
    exact sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun i => ((c.choose (i + 1) * (h ((i + 1) / 2) - h 128) : ℕ) : ℝ) * z ^ (i + 1) := ⟨_, rfl⟩
  have hg0 : ∀ i, 0 ≤ g i := fun i => by rw [hg]; positivity
  have hh' : ∑ i ∈ range (min c 255), g i ≤ H := by rw [hg]; exact hh
  have hA : ∑ i ∈ range c, (if i < 255 then g i else 0) ≤ ∑ i ∈ range (min c 255), g i := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (lt_min (mem_range.1 (mem_filter.1 hi).1) (mem_filter.1 hi).2)) fun i _ _ => hg0 i
  refine le_trans ?_ (add_le_add (hA.trans hh') ht)
  rw [hbin, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [add_comm 1 i]
  have e : (c.choose (i + 1) : ℝ) * ((h (min (i + 1) 256 / 2) : ℝ) / S) * z ^ (i + 1) * S =
      (h (min (i + 1) 256 / 2) : ℝ) * ((c.choose (i + 1) : ℝ) * z ^ (i + 1)) := by
    field_simp
  rw [e]
  by_cases hi : i < 255
  · rw [if_pos hi, min_eq_left (by omega), hg]
    have h1 : h ((i + 1) / 2) ≤ (h ((i + 1) / 2) - h 128) + h 128 := by omega
    have h2 : (h ((i + 1) / 2) : ℝ) ≤ ((h ((i + 1) / 2) - h 128 : ℕ) : ℝ) + (h 128 : ℝ) := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (c.choose (i + 1) : ℝ) * z ^ (i + 1) by positivity)
    refine h3.trans (le_of_eq ?_)
    simp only [Nat.cast_mul]
    ring
  · rw [if_neg hi, min_eq_right (by omega), zero_add]

/-- E i bounds (1 + Q)^B - 1 at the point Z i. -/
structure Mx where
  (B c tn : ℕ) (Z E : List ℕ)
def Mx.ok (v kap : ℕ) (rho : List ℕ) (x : Mx) : Bool :=
  alln (fun i => Nat.ble (hG v kap rho x.tn (i +. ♮1)) (hG v kap rho x.tn i)) ♮128 && fy (hG v kap rho x.tn ♮128) fun hJ =>
  tab (bG v kap rho x.c x.tn hJ) (min x.c 255) fun bl => alln (fun i => fy (nth x.Z i) fun Z => fy (qV x.c hJ bl Z) fun q =>
    Nat.ble (mul (pw (nrm ((♮1 <<. (48 * v)) +. q) (48 * v)) x.B) (nrm (mn (x.B *. q) (♮1 <<. (48 * v))) (48 * v))) (nth x.E i)) x.Z.length
attribute [local irreducible] Cube2.Ck.V.val mul nrm upk qV hG bG ent inv
theorem pow_sub_one_le {Q : ℝ} (h : 0 ≤ Q) (B : ℕ) : (1 + Q) ^ B - 1 ≤ (1 + Q) ^ B * min (B * Q) 1 := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ (by linarith)
  induction B with
  | zero => simp
  | succ B ih =>
    have h1 : 1 ≤ (1 + Q) ^ B := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ (1 + Q) ^ B * Q * Q * (B + 1) := by positivity
    rw [pow_succ]; push_cast; nlinarith
theorem sh1 (k : ℕ) : ((♮1 <<. k : ℕ) : ℝ) = 2 ^ k := by rw [shl_eq]; exact_mod_cast one_mul _
theorem mx_alg {Q : ℝ} {q B E : ℕ} (h0 : 0 ≤ Q) (h2 : Q ≤ q / 2 ^ E) : (1 + Q) ^ B - 1 ≤ val (mul (pw (nrm ((♮1 <<. E) +. q) E) B) (nrm (mn (B *. q) (♮1 <<. E)) E)) := by
  refine (pow_sub_one_le h0 _).trans (mul_le (by positivity) (pw_le (by positivity) (le_trans ?_ (nrm_ge _ _)) _) (le_trans ?_ (nrm_ge _ _)))
  · rw [ad, Nat.cast_add, sh1, add_div, div_self (by positivity)]; linarith
  · rw [mn_eq, Nat.cast_min, ← min_div_div_right (by positivity), mu, Nat.cast_mul, sh1, mul_div_assoc, div_self (by positivity)]
    exact min_le_min (mul_le_mul_of_nonneg_left h2 (by positivity)) le_rfl
theorem hRH_nonneg (v kap rho tn j) : 0 ≤ hRH v kap rho tn j := by unfold hRH; positivity
theorem Mx.sound {v kap : ℕ} {rho : List ℕ} {x : Mx} (h : x.ok v kap rho = true) : Antitone (hRH v kap rho x.tn) ∧
    ∀ i < x.Z.length, (1 + serQ x.c (hRH v kap rho x.tn) (nth x.Z i / 2 ^ 40)) ^ x.B - 1 ≤ val (nth x.E i) := by
  rw [Mx.ok, Bool.and_eq_true, fy_eq', tab_eq] at h
  refine ⟨antitone_nat_of_succ_le fun j => div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity), fun i hi => ?_⟩
  · rcases (by omega : min (j + 1) 256 / 2 = min j 256 / 2 ∨ min (j + 1) 256 / 2 = min j 256 / 2 + 1 ∧ min j 256 / 2 < 128) with e | e
    · rw [e]
    · rw [e.1]; exact Nat.le_of_ble_eq_true (alln_iff h.1 _ e.2)
  · have h1 := alln_iff h.2 i hi
    rw [fy_eq', fy_eq'] at h1
    have h2 := serQ_leH v kap rho x.c x.tn (nth x.Z i)
    rw [show 128 = ♮128 from (rfl)] at h2
    exact (mx_alg (sum_nonneg fun j _ => by have := hRH_nonneg v kap rho x.tn j; positivity) h2).trans (val_mono (Nat.le_of_ble_eq_true h1))

/-- At least the root of k. -/
def rt (k : ℕ) : ℕ := fy (♮1 <<. (Nat.log2 k /. ♮2)) fun a => fy ((a +. k /. a) /. ♮2 +. ♮1) fun r => cond (Nat.ble k (r *. r)) r k
/-- At least 1 / C(n, k). -/
def inv2 (n k : ℕ) : ℕ := cond (Nat.ble k ♮64 || Nat.ble n k) (inv n k) (mul (nrm (♮3 *. rt k) ♮0) (ent n k))
theorem fac_le {k : ℕ} (hk : 0 < k) : (k.factorial : ℝ) ≤ Real.exp 1 * √k * (k / Real.exp 1) ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h : Stirling.stirlingSeq (0 + k + 1) ≤ Stirling.stirlingSeq 1 := Stirling.stirlingSeq'_antitone (0 + k).zero_le
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity), Real.sqrt_mul (by norm_num)] at h
  exact h.trans_eq (by field_simp)
theorem inv2_ge {n k : ℕ} (hk : k ≤ n) : 1 / (n.choose k : ℝ) ≤ val (inv2 n k) := by
  unfold inv2
  cases h : Nat.ble k ♮64 || Nat.ble n k
  swap
  · rw [cond_true]; exact inv_ge hk
  rw [← Bool.not_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have k0 : 0 < k := by omega
  have m0 : 0 < m := by omega
  have hr : √k ≤ rt k := by
    rw [rt, fy_eq', fy_eq', Real.sqrt_le_left (by positivity), sq]
    generalize (_ +. ♮1) = r
    cases e : Nat.ble k (r *. r)
    · exact_mod_cast Nat.le_mul_self k
    · exact_mod_cast Nat.le_of_ble_eq_true e
  generalize rt k = r at hr ⊢
  rw [cond_false, ent, fy_eq', show k + m -. k = m from Nat.add_sub_cancel_left .., mu]
  refine le_trans ?_ (mul_le (by positivity) (nrm_zero _) (mul_le (by positivity) (pw_le (by positivity) (upk_ge k _ (by omega)) k) (pw_le (by positivity) (upk_ge m _ (by omega)) m)))
  have s1 := Stirling.le_factorial_stirling (k + m)
  have e0 := Real.exp_pos 1
  have s2 : Real.exp 1 * Real.exp 1 * √m ≤ 3 * √(2 * Real.pi * (k + m : ℕ)) := by
    rw [Real.sqrt_mul (by positivity), ← mul_assoc]
    refine mul_le_mul ?_ (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_left m k)) (by positivity) (by positivity)
    have : (5 / 2 : ℝ) ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d2])
    nlinarith [Real.exp_one_lt_d9]
  rw [Nat.cast_add_choose, one_div_div, div_le_iff₀ (by positivity)]
  have n0 : (0 : ℝ) < (k + m : ℕ) := by positivity
  calc _ ≤ (Real.exp 1 * √k * (k / Real.exp 1) ^ k) * (Real.exp 1 * √m * (m / Real.exp 1) ^ m) := mul_le_mul (fac_le k0) (fac_le m0) (by positivity) (by positivity)
    _ = √k * (Real.exp 1 * Real.exp 1 * √m) * ((k / Real.exp 1) ^ k * (m / Real.exp 1) ^ m) := by ring
    _ ≤ r * (3 * √(2 * Real.pi * (k + m : ℕ))) * ((k / Real.exp 1) ^ k * (m / Real.exp 1) ^ m) := by gcongr
    _ = (3 * r : ℕ) * ((k / (k + m : ℕ) : ℝ) ^ k * (m / (k + m : ℕ) : ℝ) ^ m) * (√(2 * Real.pi * (k + m : ℕ)) * ((k + m : ℕ) / Real.exp 1) ^ (k + m)) := by
      generalize ((k + m : ℕ) : ℝ) = n at *
      simp only [pow_add, div_pow]; push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left s1 (by positivity)
end
end KL.Dist
