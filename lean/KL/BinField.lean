-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinField.lean: bits, points and the basis in E. -/
import KL.Bin
import KL.Algebra
import KL.CodesKit
set_option linter.unusedSectionVars false
namespace KL.Bin
open Finset Function FlashProve FlashProve.Compiler HashCore Polynomial
open scoped ENNReal NNRat
theorem word_bits (n : ℕ) : word n = ∑ i ∈ range 64, (if n.testBit i then 1 else 0) * x ^ i := by
  have : Bf.ofNat n = ∑ i ∈ range 64, (if n.testBit i then 1 else 0) * (⟨2⟩ : Bf) ^ i := Bf.toB_injective <| by
    refine Eq.trans ?_ (map_sum Bf.toBHom _ _).symm
    unfold Bf.toB Hz.Fields.val
    refine sum_congr rfl fun i hi => ?_
    have e : (Bf.ofNat n).v.toNat = n % 2 ^ 64 := UInt64.toNat_ofNat'
    rw [e, Nat.testBit_mod_two_pow, decide_eq_true (mem_range.1 hi), Bool.true_and, map_mul, map_pow, show Bf.toBHom ⟨2⟩ = _ from Hz.Fields.val_two]
    split <;> simp
  refine (congrArg Ef.ofBHom this).trans ?_
  simp only [map_sum, map_mul, map_pow, apply_ite Ef.ofBHom, map_one, map_zero]; rfl
theorem of_words (a : ℕ → ℕ) : ∑ h ∈ range (extTop + 1), y ^ h * word (a h) = .of fun h => .ofNat (a h) := (Ef.of_sum _).symm
theorem words (a : E) : ∑ h ∈ range (extTop + 1), y ^ h * word (a.co h).toNat = a := by
  rw [of_words fun h => (a.co h).toNat]; simpa [Bf.ofNat, Bf.toNat] using Ef.of_co a
theorem co_lt (a : E) (h : ℕ) : (a.co h).toNat < 2 ^ 64 := Bf.v_lt _
/-- The monomials are independent over the bits. -/
theorem apart {b : ℕ → ℕ → E} (bits : ∀ h < extTop + 1, ∀ i < 64, b h i = 0 ∨ b h i = 1) (zero : ∑ h ∈ range (extTop + 1), ∑ i ∈ range 64, y ^ h * x ^ i * b h i = 0) : ∀ h < extTop + 1, ∀ i < 64, b h i = 0 := by
  let a (h : ℕ) : ℕ := Nat.ofBits fun i : Fin 64 => decide (b h i = 1)
  have bit (h i) (hi : i < 64) : (a h).testBit i = decide (b h i = 1) := Nat.testBit_ofBits_lt _ i hi
  have e : ∑ h ∈ range (extTop + 1), y ^ h * word (a h) = 0 := Eq.trans (sum_congr rfl fun h hh => by
    rw [word_bits, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [bit h i (mem_range.1 hi)]
    rcases bits h (mem_range.1 hh) i (mem_range.1 hi) with e | e <;> simp [e]) zero
  rw [of_words] at e
  intro h hh i hi
  have e1 : Bf.ofNat (a h) = 0 := (Ef.co_of (fun h => .ofNat (a h)) (Nat.le_of_lt_succ hh)).symm.trans ((congrArg (·.co h) e).trans (Ef.co_zero h))
  have e2 : a h % 2 ^ 64 = 0 := (UInt64.toNat_ofNat' (n := a h)).symm.trans (congrArg Bf.toNat e1)
  rw [Nat.mod_eq_of_lt (Nat.ofBits_lt_two_pow _)] at e2
  refine (bits h hh i hi).resolve_right fun one => ?_
  have := bit h i hi
  rw [show a h = 0 from e2] at this
  simp [one] at this

theorem cantor : ∀ i < 31, HashPts.be (i + 1) * HashPts.be (i + 1) + HashPts.be (i + 1) = HashPts.be i := by decide +kernel
theorem point_low (i : ℕ) : point i = (∑ l ∈ range 31, if (i / 2).testBit l then .ofB (HashPts.be (l + 1)) else 0) + if i.testBit 0 then 1 else 0 := by
  simp only [point, sum_range_succ' _ 31, Nat.testBit_succ]; rfl
theorem point_half {i : ℕ} (h : i < 2 ^ 32) : point i ^ 2 + point i = point (i / 2) := by
  rw [point_low i, CharTwo.add_sq, CharTwo.sum_sq, add_add_add_comm, ← sum_add_distrib, point, sum_range_succ _ 31, Nat.testBit_lt_two_pow (by omega : i / 2 < 2 ^ 31)]
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    split
    · rw [sq, ← Ef.ofB_mul, ← Ef.ofB_add, cantor l (mem_range.1 hl)]
    · simp
  · split <;> simp [CharTwo.add_self_eq_zero]
theorem point_inj : Set.InjOn point (Set.Iio (2 ^ 32)) := by
  have : ∀ k ≤ 32, ∀ i < 2 ^ k, ∀ j < 2 ^ k, point i = point j → i = j := fun k => by
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk i hi j hj e
      have top := Nat.pow_le_pow_right two_pos hk
      have half := ih (by omega) (i / 2) (by omega) (j / 2) (by omega) (by rw [← point_half (by omega), ← point_half (by omega), e])
      rw [point_low, point_low, half, add_right_inj] at e
      simp only [Nat.testBit_zero, decide_eq_true_eq] at e
      split_ifs at e <;> first | omega | simp at e
  exact fun i hi j hj => this 32 le_rfl i hi j hj

theorem level_poly : ∀ l, ∃ P : Bf[X], P.IsMonicOfDegree (2 ^ l) ∧ ∀ v, aeval v P = level v l
  | 0 => ⟨X, isMonicOfDegree_X _, aeval_X⟩
  | l + 1 => by
    obtain ⟨P, a, b⟩ := level_poly l
    refine ⟨P ^ 2 + P, (a.pow 2).add_right (by rw [a.natDegree_eq]; have := Nat.two_pow_pos l; omega), fun v => by simp [level, b]⟩
theorem basis_low (j : ℕ) : ∃ P : Bf[X], P.IsMonicOfDegree (j % 2 ^ 32) ∧ ∀ v, aeval v P = basis j v := by
  unfold basis
  induction 32 with
  | zero => exact ⟨1, by simp [Nat.mod_one], by simp⟩
  | succ m ih =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨Q, c, d⟩ := level_poly m
    simp only [prod_range_succ, ← b, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases j.testBit m
    · exact ⟨P, by simpa using a, by simp⟩
    · exact ⟨P * Q, by simpa using a.mul c, by simp [d]⟩
theorem basis_poly (j : ℕ) : ∃ P : E[X], P.IsMonicOfDegree (j % 2 ^ 32) ∧ ∀ v, P.eval v = basis j v :=
  let ⟨P, a, b⟩ := basis_low j; ⟨P.map (algebraMap _ _), ⟨(natDegree_map _).trans a.natDegree_eq, a.monic.map _⟩, fun v => (eval_map_algebraMap P v).trans (b v)⟩
section
variable {K : Type} [Field K] {P : ℕ → K[X]}
theorem degree_mix (w : ℕ → K) {len : ℕ} (h : ∀ c < len, (P c).IsMonicOfDegree c) {m : ℕ} (hm : len ≤ m) : (∑ c ∈ range len, C (w c) * P c).coeff m = 0 := by
  rw [finsetSum_coeff]
  refine sum_eq_zero fun c hc => ?_
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((h c (mem_range.1 hc)).natDegree_eq.trans_lt ((mem_range.1 hc).trans_le hm)), mul_zero]
theorem top {c : ℕ} (h : (P c).IsMonicOfDegree c) : (P c).coeff c = 1 := by simpa only [h.natDegree_eq] using h.monic.coeff_natDegree
theorem onto : ∀ len, (∀ c < len, (P c).IsMonicOfDegree c) → ∀ Q : K[X], (∀ m, len ≤ m → Q.coeff m = 0) → ∃ w : ℕ → K, ∑ c ∈ range len, C (w c) * P c = Q
  | 0, _, Q, hQ => ⟨0, by ext m; simp [hQ]⟩
  | len + 1, h, Q, hQ => by
    have last := h len (by omega)
    obtain ⟨w, e⟩ := onto len (fun c hc => h c (by omega)) (Q - C (Q.coeff len) * P len) fun m hm => by
      rw [coeff_sub, coeff_C_mul]
      rcases hm.eq_or_lt with rfl | lt
      · rw [top last, mul_one, sub_self]
      · rw [hQ m lt, coeff_eq_zero_of_natDegree_lt (last.natDegree_eq.trans_lt lt), mul_zero, sub_self]
    refine ⟨update w len (Q.coeff len), ?_⟩
    rw [sum_range_succ, update_self, sum_congr rfl fun c hc => by rw [update_of_ne (mem_range.1 hc).ne], e, sub_add_cancel]
theorem into {w w' : ℕ → K} : ∀ len, (∀ c < len, (P c).IsMonicOfDegree c) → ∑ c ∈ range len, C (w c) * P c = ∑ c ∈ range len, C (w' c) * P c → ∀ c < len, w c = w' c
  | 0, _, _ => nofun
  | len + 1, h, e => by
    have low : ∀ c < len, (P c).IsMonicOfDegree c := fun c hc => h c (by omega)
    rw [sum_range_succ, sum_range_succ] at e
    have last := congrArg (coeff · len) e
    simp only [coeff_add, degree_mix _ low le_rfl, coeff_C_mul, top (h len (by omega)), mul_one, zero_add] at last
    rw [last, add_left_inj] at e
    exact Nat.forall_lt_succ_right.2 ⟨into len low e, last⟩
end
/-- Rows in the basis are the polynomials of degree under len, one to one. -/
theorem enc_poly {len : ℕ} (h : len ≤ 2 ^ 32) : (∀ w, ∃ u, ∀ v, enc w len v = evalF u len v) ∧ (∀ u, ∃ w, ∀ v, enc w len v = evalF u len v) ∧
    ∀ w w', (∀ v, enc w len v = enc w' len v) → ∀ c < len, w c = w' c := by
  choose P a b using basis_poly
  have monic : ∀ c < len, (P c).IsMonicOfDegree c := fun c hc => by simpa only [Nat.mod_eq_of_lt (hc.trans_le h)] using a c
  have value (w v) : enc w len v = (∑ c ∈ range len, C (w c) * P c).eval v := by simp [enc, eval_finsetSum, b]
  have small (w : ℕ → E) : (∑ c ∈ range len, C (w c) * P c).degree < len := (degree_lt_iff_coeff_zero _ _).2 fun m => degree_mix w monic
  refine ⟨fun w => ⟨_, fun v => (value w v).trans (CodesKit.evalF_coeff (small w) v).symm⟩, fun u => ?_, fun w w' e => into len monic ?_⟩
  · obtain ⟨w, e⟩ := onto len monic _ ((degree_lt_iff_coeff_zero _ _).1 (CodesKit.degree_polyOf u len))
    exact ⟨w, fun v => by rw [value, e, CodesKit.eval_polyOf]⟩
  · have large : (len : WithBot ℕ) ≤ #(univ : Finset E) := by
      rw [card_univ, Ef.card_eq]; exact Nat.cast_le.2 (h.trans (Nat.pow_le_pow_right two_pos (by omega)))
    exact eq_of_degrees_lt_of_eval_finset_eq univ ((small w).trans_le large) ((small w').trans_le large) fun v _ => by rw [← value, ← value, e]
end KL.Bin
