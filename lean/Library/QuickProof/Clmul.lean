-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
QuickProof/Clmul.lean: the laws of ThirdParty/BoringSSL/Clmul. A class of bits is a number with digits 0 or 1 in base 16; a class of 15 digits
times a class has digits below 16, whose low bits are the coefficients of the product in GF(2)[t].
-/
import ThirdParty.BoringSSL.Clmul
import HashCoreProof.Fast.BinWord
namespace Quick
open HashCore HashCore.BinWord Hz.Fields Polynomial

namespace Clmul

/-- The bits of any number as a polynomial in t. -/
noncomputable def pv (n : ℕ) : B := Nat.ofDigits t (Nat.digits 2 n)

theorem pv_zero : pv 0 = 0 := by rw [pv, Nat.digits_zero]; rfl

theorem pv_step (n : ℕ) : pv n = ((n % 2 : ℕ) : B) + t * pv (n / 2) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [pv_zero]
  · rw [pv, Nat.digits_def' (by norm_num) h, Nat.ofDigits]; rfl

theorem pv_bit {d : ℕ} (h : d ≤ 1) : pv d = (d : B) := by
  rw [pv_step, show d / 2 = 0 by omega, show d % 2 = d by omega, pv_zero]; simp

theorem pv_split (k a b : ℕ) (hb : b < 2 ^ k) : pv (2 ^ k * a + b) = t ^ k * pv a + pv b := by
  induction k generalizing b with
  | zero => rw [show b = 0 by omega, pv_zero]; simp
  | succ k ih =>
    have e : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by ring
    rw [pow_succ] at hb
    rw [pv_step, pv_step b, e, show (2 * (2 ^ k * a) + b) % 2 = b % 2 by omega,
      show (2 * (2 ^ k * a) + b) / 2 = 2 ^ k * a + b / 2 by omega, ih _ (by omega)]
    ring

theorem pv_shift (k a : ℕ) : pv (2 ^ k * a) = t ^ k * pv a := by
  have := pv_split k a 0 (by positivity)
  rwa [pv_zero, add_zero, add_zero] at this

theorem pv_val (n : ℕ) (h : n < 2 ^ 64) : pv n = val n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, pv_zero, val_zero]
    · rw [pv_step, val_div n 1 h, ih _ (by omega) (by omega), pow_one, pow_one]
      rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e, val_zero, val_one]

theorem pv_E (c : ℕ → ℕ) (hc : ∀ k, c k < 16) (n : ℕ) :
    pv (E c n) = ∑ k ∈ Finset.range n, pv (c k) * (t ^ 4) ^ k := by
  induction n generalizing c with
  | zero => simp [E, pv_zero]
  | succ n ih =>
    rw [E_succ, pv_split _ _ _ (hc 0), ih _ fun k => hc _, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The bits of a shifted number with digits 0 or 1. -/
theorem bit_E (d : ℕ → ℕ) (hd : ∀ k, d k ≤ 1) (r n j : ℕ) :
    (2 ^ r * E d n).testBit j = true ↔ r ≤ j ∧ j - r < 4 * n ∧ (j - r) % 4 = 0 ∧ d ((j - r) / 4) = 1 := by
  rw [Nat.testBit_two_pow_mul, E_testBit d fun k => by have := hd k; omega]
  have h := hd ((j - r) / 4)
  generalize d ((j - r) / 4) = x at h
  generalize (j - r) % 4 = m
  have : x.testBit m = true ↔ m = 0 ∧ x = 1 := by
    interval_cases x
    · simp
    · simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  by_cases h2 : j - r < 4 * n <;> simp [h2, this]

theorem class_eq (x r : ℕ) (hx : x < 2 ^ 64) (hr : r < 4) : x &&& N r = 2 ^ r * E (dg x r) 16 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, bit_E _ (dg_le x r), Nat.testBit_and, Bool.and_eq_true, dg, Bool.toNat_eq_one]
  constructor
  · rintro ⟨h1, h2⟩
    have hj : j < 64 := by
      by_contra h
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h1
      exact absurd h1 (by simp)
    rw [N_testBit r hr j hj, decide_eq_true_iff] at h2
    rw [show 4 * ((j - r) / 4) + r = j by omega]
    exact ⟨by omega, by omega, by omega, h1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [show 4 * ((j - r) / 4) + r = j by omega] at h4
    rw [N_testBit r hr j (by omega), decide_eq_true_iff]
    exact ⟨h4, by omega⟩

theorem NN_testBit : ∀ r < 4, ∀ j < 128, (2 ^ 64 * N r + N r).testBit j = decide (j % 4 = r) := by decide +kernel

theorem and_NN (c : ℕ → ℕ) (hc : ∀ k, c k < 16) (n e u : ℕ) (hu : u < 4) (he : e % 4 = u) (h : 2 ^ e * E c n < 2 ^ 128) :
    (2 ^ e * E c n) &&& (2 ^ 64 * N u + N u) = 2 ^ e * E (fun k => c k % 2) n := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 128
  · rw [Bool.eq_iff_iff, bit_E _ fun k => by omega, Nat.testBit_and, NN_testBit u hu j hj, Nat.testBit_two_pow_mul, E_testBit c hc]
    simp only [Bool.and_eq_true, decide_eq_true_iff, ge_iff_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : (j - e) % 4 = 0 := by omega
      split at h2
      · rw [h4, Nat.testBit_zero, decide_eq_true_iff] at h2
        exact ⟨h1, ‹_›, h4, h2⟩
      · exact absurd h2 (by simp)
    · rintro ⟨h1, h2, h3, h4⟩
      rw [if_pos h2, h3, Nat.testBit_zero, decide_eq_true_iff]
      exact ⟨⟨h1, h4⟩, by omega⟩
  · have l : E (fun k => c k % 2) n ≤ E c n :=
      Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (Nat.mod_le _ _)
    have b : 2 ^ 128 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_le_of_lt Nat.and_le_left h) b),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left _ l) h) b)]

/-- The polynomial of sixteen digits. -/
noncomputable def pq (a : ℕ → ℕ) : ℕ[X] := ∑ i ∈ Finset.range 16, C (a i) * X ^ i

theorem eval_pq (a : ℕ → ℕ) : (pq a).eval 16 = E a 16 := by
  simp [pq, E, eval_finsetSum]

theorem ev_pq (a : ℕ → ℕ) (ha : ∀ k, a k ≤ 1) : ev (pq a) = pv (E a 16) := by
  rw [pv_E a fun k => by have := ha k; omega]
  simp [ev, pq, pv_bit (ha _)]

theorem coeff_lt (a b : ℕ → ℕ) (ha : ∀ k, a k ≤ 1) (h0 : a 0 = 0) (hb : ∀ k, b k ≤ 1) (k : ℕ) :
    (pq a * pq b).coeff k < 16 := by
  have hq : ∀ i, (pq b).coeff i ≤ 1 := fun i => by
    simp only [pq, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
    split
    · exact hb i
    · omega
  generalize pq b = q at hq
  rw [pq, Finset.sum_mul, finsetSum_coeff, Finset.sum_range_succ', h0]
  have : ∑ i ∈ Finset.range 15, (C (a (i + 1)) * X ^ (i + 1) * q).coeff k ≤ ∑ _i ∈ Finset.range 15, 1 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split
    · exact Nat.mul_le_mul (ha _) (hq _)
    · omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
  simp only [map_zero, zero_mul, coeff_zero]
  omega

theorem and_lt {x : ℕ} (y : ℕ) (hx : x < 2 ^ 64) : x &&& y < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_left hx

/-- One masked product of classes is the product in B. -/
theorem hole (x y r s u : ℕ) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hr : r < 4) (hs : s < 4) (hu : u < 4)
    (he : (r + s) % 4 = u) (h0 : x.testBit r = false) :
    pv (((x &&& N r) * (y &&& N s)) &&& (2 ^ 64 * N u + N u)) = val (x &&& N r) * val (y &&& N s) := by
  have hb : (x &&& N r) * (y &&& N s) < 2 ^ 128 :=
    lt_of_lt_of_eq (Nat.mul_lt_mul'' (and_lt _ hx) (and_lt _ hy)) (by norm_num)
  have hc := coeff_lt (dg x r) (dg y s) (dg_le x r) (by simp [dg, h0]) (dg_le y s)
  have hP : (x &&& N r) * (y &&& N s) = 2 ^ (r + s) * E (pq (dg x r) * pq (dg y s)).coeff
      ((pq (dg x r) * pq (dg y s)).natDegree + 1) := by
    rw [class_eq x r hx hr, class_eq y s hy hs, E.eq_1 (Polynomial.coeff _), ← eval_eq_sum_range, eval_mul, eval_pq, eval_pq]; ring
  have hv : ev (pq (dg x r) * pq (dg y s)) = ∑ k ∈ Finset.range ((pq (dg x r) * pq (dg y s)).natDegree + 1),
      pv ((pq (dg x r) * pq (dg y s)).coeff k % 2) * (t ^ 4) ^ k := by
    generalize pq (dg x r) * pq (dg y s) = q
    show eval₂ (Nat.castRingHom B) (t ^ 4) q = _
    rw [eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pv_bit (by omega), cast_mod2]; rfl
  rw [← pv_val _ (and_lt _ hx), ← pv_val _ (and_lt _ hy), hP, and_NN _ hc _ _ u hu he (hP ▸ hb), pv_shift,
    pv_E _ fun k => by omega, ← hv, map_mul, ev_pq _ (dg_le x r), ev_pq _ (dg_le y s), class_eq x r hx hr, class_eq y s hy hs,
    pv_shift, pv_shift]
  ring

/-- A number below 16 times a class has no overlap. -/
theorem small (e y s : ℕ) (he : e < 16) (hy : y < 2 ^ 64) (hs : s < 4) :
    pv (e * (y &&& N s)) = val e * val (y &&& N s) := by
  have hd := dg_le y s
  have e1 : e * (y &&& N s) = 2 ^ s * E (fun k => e * dg y s k) 16 := by
    rw [class_eq y s hy hs, mul_left_comm, E, E, Finset.mul_sum]
    simp only [mul_assoc]
  rw [e1, ← pv_val _ (and_lt _ hy), ← pv_val e (by omega), class_eq y s hy hs, pv_shift, pv_shift,
    pv_E _ fun k => lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left e (hd k)) he,
    pv_E _ fun k => by have := hd k; omega, mul_left_comm, Finset.mul_sum (a := pv e)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have : dg y s k = 0 ∨ dg y s k = 1 := by have := hd k; omega
  rcases this with h | h <;> simp [h, pv_bit]

theorem val_classes (x : ℕ) (hx : x < 2 ^ 64) :
    val x = val (x &&& N 0) + val (x &&& N 1) + val (x &&& N 2) + val (x &&& N 3) := by
  have e : x = (((x &&& N 0) ^^^ (x &&& N 1)) ^^^ (x &&& N 2)) ^^^ (x &&& N 3) := by
    rw [← Nat.and_xor_distrib_left, ← Nat.and_xor_distrib_left, ← Nat.and_xor_distrib_left]
    have : ((N 0 ^^^ N 1) ^^^ N 2) ^^^ N 3 = 2 ^ 64 - 1 := by decide +kernel
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  conv_lhs => rw [e]
  rw [val_xor, val_xor, val_xor]

theorem wv_pv (w : Bf.Wd) : wv w = pv (2 ^ 64 * w.hi.toNat + w.lo.toNat) := by
  rw [pv_split _ _ _ w.lo.toNat_lt, pv_val _ w.lo.toNat_lt, pv_val _ w.hi.toNat_lt, wv, add_comm]

theorem clM_n (x y : UInt64) : 2 ^ 64 * (clM x y).hi.toNat + (clM x y).lo.toNat = x.toNat * y.toNat := by
  simp only [clM, mulHi_n, UInt64.toNat_mul]
  exact Nat.div_add_mod _ _

theorem wv_clM (x y : UInt64) : wv (clM x y) = pv (x.toNat * y.toNat) := by rw [wv_pv, clM_n]

/-- The value of the bits of w under the mask k. -/
noncomputable def mv (w : Bf.Wd) (k : UInt64) : B := wv ⟨w.lo &&& k, w.hi &&& k⟩

theorem wv_clAdd (s w : Bf.Wd) (k : UInt64) : wv (clAdd s w k) = wv s + mv w k := wv_add s ⟨w.lo &&& k, w.hi &&& k⟩

theorem mv_add (a b : Bf.Wd) (k : UInt64) : mv (a.add b) k = mv a k + mv b k := by
  simp only [mv, wv, Bf.Wd.add, UInt64.toNat_xor, UInt64.toNat_and, Nat.and_xor_distrib_right, val_xor]
  ring

theorem mv_clM (x y k : UInt64) : mv (clM x y) k = pv ((x.toNat * y.toNat) &&& (2 ^ 64 * k.toNat + k.toNat)) := by
  rw [mv, wv_pv, ← clM_n]
  congr 1
  generalize clM x y = w
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [UInt64.toNat_and]
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (and_lt _ w.lo.toNat_lt), Nat.testBit_two_pow_mul_add _ w.lo.toNat_lt,
    Nat.testBit_two_pow_mul_add _ k.toNat_lt]
  split <;> rw [Nat.testBit_and]

theorem wv_clWide (a b : UInt64) : wv (clWide a b) = val a.toNat * val b.toNat := by
  have n0 : kB0.toNat = N 0 := by decide +kernel
  have n1 : kB1.toNat = N 1 := by decide +kernel
  have n2 : kB2.toNat = N 2 := by decide +kernel
  have n3 : kB3.toNat = N 3 := by decide +kernel
  have ne : kBe.toNat = 2 ^ 4 - 1 := by decide +kernel
  have hb := b.toNat_lt
  have hc := (a ^^^ (a &&& kBe)).toNat_lt
  have he : (a &&& kBe).toNat < 16 := by
    rw [UInt64.toNat_and, ne, Nat.and_two_pow_sub_one_eq_mod]; omega
  have ha : val a.toNat = val (a ^^^ (a &&& kBe)).toNat + val (a &&& kBe).toNat := by
    rw [← val_xor, UInt64.toNat_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have h0 : ∀ r < 4, (a ^^^ (a &&& kBe)).toNat.testBit r = false := fun r hr => by
    rw [UInt64.toNat_xor, UInt64.toNat_and, ne, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    simp [hr]
  simp only [clWide]
  rw [ha]
  generalize a ^^^ (a &&& kBe) = c at *
  generalize a &&& kBe = e at *
  have H (r s u : ℕ) (h : r < 4 ∧ s < 4 ∧ u < 4 ∧ (r + s) % 4 = u) :=
    hole c.toNat b.toNat r s u hc hb h.1 h.2.1 h.2.2.1 h.2.2.2 (h0 r h.1)
  have S (s : ℕ) (h : s < 4) := small e.toNat b.toNat s he hb h
  simp only [wv_clAdd, clM4, wv_add, mv_add, mv_clM, wv_clM, UInt64.toNat_and, n0, n1, n2, n3]
  rw [S 0 (by decide), S 1 (by decide), S 2 (by decide), S 3 (by decide),
    H 0 0 0 (by decide), H 1 3 0 (by decide), H 2 2 0 (by decide), H 3 1 0 (by decide),
    H 0 1 1 (by decide), H 1 0 1 (by decide), H 2 3 1 (by decide), H 3 2 1 (by decide),
    H 0 2 2 (by decide), H 1 1 2 (by decide), H 2 0 2 (by decide), H 3 3 2 (by decide),
    H 0 3 3 (by decide), H 1 2 3 (by decide), H 2 1 3 (by decide), H 3 0 3 (by decide),
    val_classes c.toNat hc, val_classes b.toNat hb]
  ring

end Clmul

end Quick
