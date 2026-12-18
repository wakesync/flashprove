-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdField.lean: the field G = GF(2)[T] / (T ^ 127 + T ^ 63 + 1), powers of T and logarithms. -/
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Algebra.Ring.MinimalAxioms
namespace KL
open Finset Function Polynomial

/-- The order of G's units. -/
def ell : ℕ := 2 ^ 127 - 1
instance ell_prime : Fact ell.Prime := ⟨show (mersenne 127).Prime from lucas_lehmer_sufficiency _ (by simp) (by norm_num)⟩
/-- Bit b is the coefficient of T ^ b. -/
structure Gf where
  v : BitVec 127
deriving DecidableEq, Inhabited

namespace Gf
/-- The element with the low 127 bits. -/
def ofNat (n : ℕ) : Gf := ⟨BitVec.ofNat 127 n⟩
/-- Two words, without bit 127. -/
def ofWords (a b : ℕ) : Gf := ofNat (a % 2 ^ 64 + 2 ^ 64 * (b % 2 ^ 63))
def toNat (a : Gf) : ℕ := a.v.toNat
def bit (a : Gf) (b : ℕ) : Bool := a.toNat.testBit b
instance : Zero Gf := ⟨⟨0#127⟩⟩
instance : One Gf := ⟨⟨1#127⟩⟩
instance : Add Gf := ⟨fun a b => ⟨a.v ^^^ b.v⟩⟩
instance : Neg Gf := ⟨fun a => a⟩
instance : Sub Gf := ⟨fun a b => a + b⟩
def T : Gf := ⟨2#127⟩
/-- T ^ 127 = T ^ 63 + 1. -/
def wrap : Gf := ⟨BitVec.ofNat 127 (2 ^ 63 + 1)⟩
def mulT (a : Gf) : Gf := ⟨a.v <<< 1⟩ + if a.bit 126 then wrap else 0
/-- a times n bits of b from k on. -/
def horner (a b : Gf) : ℕ → ℕ → Gf
  | 0, _ => 0
  | n + 1, k => (horner a b n (k + 1)).mulT + if b.bit k then a else 0
instance : Mul Gf := ⟨fun a b => horner a b 127 0⟩
def powF : ℕ → Gf → ℕ → Gf
  | 0, _, _ => 1
  | f + 1, a, n => if n = 0 then 1 else (if n % 2 = 1 then a else 1) * powF f (a * a) (n / 2)
def pow (a : Gf) (n : ℕ) : Gf := powF (n.log2 + 1) a n
instance : Pow Gf ℕ := ⟨pow⟩
instance : Inv Gf := ⟨fun a => a ^ (ell - 1)⟩
instance : Div Gf := ⟨fun a b => a * b⁻¹⟩

theorem toNat_lt (a : Gf) : a.toNat < 2 ^ 127 := a.v.isLt
@[ext] theorem ext_toNat {a b : Gf} (h : a.toNat = b.toNat) : a = b := by cases a; cases b; exact congrArg _ (BitVec.eq_of_toNat_eq h)
theorem toNat_ofNat (n : ℕ) : (ofNat n).toNat = n % 2 ^ 127 := BitVec.toNat_ofNat _ _
@[simp] theorem ofNat_toNat (a : Gf) : ofNat a.toNat = a := ext_toNat (by rw [toNat_ofNat, Nat.mod_eq_of_lt a.toNat_lt])
theorem bit_add (a b : Gf) (i : ℕ) : (a + b).bit i = xor (a.bit i) (b.bit i) := by
  show (a.v ^^^ b.v).toNat.testBit i = _
  rw [BitVec.toNat_xor, Nat.testBit_xor]; rfl
theorem bit_ge (a : Gf) {i : ℕ} (h : 127 ≤ i) : a.bit i = false := Nat.testBit_lt_two_pow (a.toNat_lt.trans_le (Nat.pow_le_pow_right two_pos h))
theorem bit_ofNat (n : ℕ) {i : ℕ} (h : i < 127) : (ofNat n).bit i = n.testBit i := by rw [bit, toNat_ofNat, Nat.testBit_mod_two_pow]; simp [h]
theorem ext_bits {a b : Gf} (h : ∀ i < 127, a.bit i = b.bit i) : a = b :=
  ext_toNat (Nat.eq_of_testBit_eq fun i => if hi : i < 127 then h i hi else (a.bit_ge (by omega)).trans (b.bit_ge (by omega)).symm)

/-- The element's polynomial at θ. -/
def ev {K : Type} [CommRing K] (θ : K) (a : Gf) : K := ∑ b ∈ range 127, if a.bit b then θ ^ b else 0
section
variable {K : Type} [CommRing K] [CharP K 2] {θ : K}
theorem ev_add (a b : Gf) : ev θ (a + b) = ev θ a + ev θ b := by
  rw [ev, ev, ev, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [bit_add]; cases a.bit i <;> cases b.bit i <;> simp [CharTwo.add_self_eq_zero]
omit [CharP K 2] in
theorem ev_of (a : Gf) (s : Finset ℕ) (h : ∀ i < 127, a.bit i = decide (i ∈ s)) (low : ∀ i ∈ s, i < 127) : ev θ a = ∑ i ∈ s, θ ^ i := by
  rw [ev, ← sum_filter]
  exact sum_congr (Finset.ext fun i => by rw [mem_filter, mem_range]; exact ⟨fun c => by simpa [h i c.1] using c.2, fun c => ⟨low i c, by simpa [h i (low i c)] using c⟩⟩) fun _ _ => rfl
omit [CharP K 2] in
theorem ev_zero : ev θ 0 = 0 := (ev_of 0 ∅ (by decide +kernel) (by simp)).trans sum_empty
omit [CharP K 2] in
theorem ev_one : ev θ 1 = 1 := (ev_of 1 {0} (by decide +kernel) (by simp)).trans (by simp)
omit [CharP K 2] in
theorem ev_T : ev θ T = θ := (ev_of T {1} (by decide +kernel) (by simp)).trans (by simp)
variable (root : θ ^ 127 = θ ^ 63 + 1)
include root
theorem ev_mulT (a : Gf) : ev θ a.mulT = θ * ev θ a := by
  have hb : ∀ i, bit ⟨a.v <<< 1⟩ (i + 1) = (decide (i + 1 < 127) && a.bit i) := fun i => by
    show (a.v <<< 1).getLsbD (i + 1) = (_ && a.v.getLsbD i)
    simp [BitVec.getLsbD_shiftLeft]
  have h0 : bit ⟨a.v <<< 1⟩ 0 = false := by
    show (a.v <<< 1).getLsbD 0 = _
    simp
  rw [mulT, ev_add, ev, sum_range_succ', ev.eq_1 θ a, sum_range_succ _ 126, mul_add, mul_sum, h0]
  congr 1
  · rw [if_neg (by simp), add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [hb, decide_eq_true (by have := mem_range.1 hi; omega), Bool.true_and]
    split_ifs <;> simp [pow_succ']
  · split_ifs
    · rw [ev_of wrap {63, 0} (by decide +kernel) (by simp), ← pow_succ', root]; simp
    · simp [ev_zero]
theorem ev_horner (a b : Gf) : ∀ n k, ev θ (horner a b n k) = ev θ a * ∑ i ∈ range n, if b.bit (k + i) then θ ^ i else 0
  | 0, _ => by simp [horner, ev_zero]
  | n + 1, k => by
    rw [horner, ev_add, ev_mulT root, ev_horner a b n, sum_range_succ', mul_add, mul_left_comm, mul_sum (a := θ)]
    congr 1
    · refine congrArg _ (sum_congr rfl fun i _ => ?_)
      rw [show k + 1 + i = k + (i + 1) by omega]; split_ifs <;> simp [pow_succ']
    · rw [Nat.add_zero]; split_ifs <;> simp [ev_zero]
theorem ev_mul (a b : Gf) : ev θ (a * b) = ev θ a * ev θ b := (ev_horner root a b 127 0).trans (by simp [ev])
theorem ev_powF : ∀ (f : ℕ) (a : Gf) (n : ℕ), n < 2 ^ f → ev θ (powF f a n) = ev θ a ^ n
  | 0, a, n, h => by obtain rfl : n = 0 := by omega
                     simp [powF, ev_one]
  | f + 1, a, n, h => by
    rw [powF]; split_ifs with h0 h1
    · simp [h0, ev_one]
    all_goals rw [ev_mul root, ev_powF f _ _ (by omega), ev_mul root, ← sq, ← pow_mul]
    · conv_rhs => rw [← Nat.mod_add_div n 2, h1, pow_add, pow_one]
    · rw [ev_one, one_mul]; congr 1; omega
theorem ev_pow (a : Gf) (n : ℕ) : ev θ (pow a n) = ev θ a ^ n := ev_powF root _ a n Nat.lt_log2_self
end

@[irreducible] noncomputable def modulus : (ZMod 2)[X] := X ^ 127 + (X ^ 63 + 1)
theorem modulus_def : modulus = X ^ 127 + (X ^ 63 + 1) := by delta modulus; with_reducible rfl
theorem modulus_deg : modulus.natDegree = 127 := by rw [modulus_def]; compute_degree!
local notation "θ" => AdjoinRoot.root modulus
instance : Nontrivial (AdjoinRoot modulus) := by
  have : 0 < modulus.natDegree := by have := modulus_deg; omega
  generalize modulus = f at this ⊢
  exact AdjoinRoot.nontrivial f (natDegree_pos_iff_degree_pos.1 this).ne'
instance : CharP (AdjoinRoot modulus) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by rw [← map_ofNat (AdjoinRoot.of modulus) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero])
theorem root_eq : θ ^ 127 = θ ^ 63 + 1 := by
  have := AdjoinRoot.mk_eq_zero.2 (dvd_of_eq modulus_def)
  simp only [map_add, map_pow, map_one, AdjoinRoot.mk_X] at this
  exact CharTwo.add_eq_zero.1 this
theorem ev_inj : Injective (ev θ) := fun a b h => by
  have mk (a : Gf) : ev θ a = AdjoinRoot.mk modulus (ev X a) := by simp [ev, apply_ite (AdjoinRoot.mk modulus)]
  have co (a : Gf) (i) : (ev (X : (ZMod 2)[X]) a).coeff i = if i < 127 ∧ a.bit i then 1 else 0 := by
    simp only [ev, finsetSum_coeff, apply_ite (coeff · i), coeff_X_pow, coeff_zero]
    rw [sum_eq_single i (fun j _ ne => by rw [if_neg ne.symm, ite_self]) fun out => if_neg (by rw [a.bit_ge (not_lt.1 (mt mem_range.2 out))]; exact Bool.false_ne_true), if_pos rfl]
    by_cases hi : i < 127
    · simp only [hi, true_and]
    · simp only [hi, a.bit_ge (not_lt.1 hi), false_and, Bool.false_eq_true]
  have low (a : Gf) : (ev (X : (ZMod 2)[X]) a).natDegree ≤ 126 := natDegree_le_iff_coeff_eq_zero.2 fun i hi => by rw [co, if_neg (by omega)]
  rw [mk, mk] at h
  have ca := co a
  have cb := co b
  clear co mk
  have small := (natDegree_sub_le _ _).trans (max_le (low a) (low b))
  clear low
  generalize ev (X : (ZMod 2)[X]) a = P at *
  generalize ev (X : (ZMod 2)[X]) b = Q at *
  have e := sub_eq_zero.1 (eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_mk.1 h) (by have := modulus_deg; omega))
  refine ext_bits fun i hi => ?_
  have := congrArg (coeff · i) e
  simp only [ca, cb, hi, true_and] at this
  revert this; cases a.bit i <;> cases b.bit i <;> simp

instance ring : CommRing Gf :=
  { CommRing.ofMinimalAxioms (R := Gf)
      (fun a b c => ev_inj (by simp only [ev_add, add_assoc]))
      (fun a => ev_inj (by rw [ev_add, ev_zero, zero_add]))
      (fun a => ev_inj (by show ev _ (a + a) = _; rw [ev_add, ev_zero, CharTwo.add_self_eq_zero]))
      (fun a b c => ev_inj (by simp only [ev_mul root_eq, mul_assoc]))
      (fun a b => ev_inj (by simp only [ev_mul root_eq, mul_comm]))
      (fun a => ev_inj (by rw [ev_mul root_eq, ev_one, one_mul]))
      (fun a b c => ev_inj (by simp only [ev_mul root_eq, ev_add, mul_add])) with
    sub := fun a b => a + b
    sub_eq_add_neg := fun _ _ => rfl
    npow := fun n a => pow a n
    npow_zero := fun a => ev_inj ((ev_pow root_eq a 0).trans (by rw [pow_zero]; exact ev_one.symm))
    npow_succ := fun n a => ev_inj ((ev_pow root_eq a (n + 1)).trans (by rw [pow_succ, ← ev_pow root_eq]; exact (ev_mul root_eq _ _).symm)) }
noncomputable instance : Fintype Gf := Fintype.ofEquiv (Fin (2 ^ 127)) ⟨fun i => ⟨.ofFin i⟩, fun a => a.v.toFin, fun _ => rfl, fun _ => rfl⟩
theorem card_eq : Fintype.card Gf = 2 ^ 127 := by rw [Fintype.ofEquiv_card, Fintype.card_fin]
/-- T squared again and again: each step is one product of written numbers. -/
theorem T_squares : ∃ L : List ℕ, T = ofNat (L.getD 0 0) ∧ ofNat (L.getD 127 0) = T ∧ ∀ i < 127, ofNat (L.getD i 0) * ofNat (L.getD i 0) = ofNat (L.getD (i + 1) 0) := ⟨[
  2, 4, 16,
  256, 65536, 4294967296,
  18446744073709551616, 18446744073709551618, 18446744073709551622,
  18446744073709551638, 18446744073709551894, 18446744073709617430,
  18446744078004584726, 4295033110, 18446744078004584724,
  4295033106, 18446744078004584708, 4295032850,
  18446744078004519172, 65554, 4294967556,
  18446744073709617168, 18446744078004519170, 65542,
  4294967316, 18446744073709551888, 18446744073709617410,
  18446744078004584454, 4294967318, 18446744073709551892,
  18446744073709617426, 18446744078004584710, 4295032854,
  18446744078004519188, 65810, 4295033092,
  18446744078004584464, 4294967554, 18446744073709617156,
  18446744078004518930, 262, 65556,
  4294967568, 18446744073709617408, 18446744078004584450,
  4294967302, 18446744073709551636, 18446744073709551890,
  18446744073709617414, 18446744078004584470, 4294967574,
  18446744073709617428, 18446744078004584722, 4295033094,
  18446744078004584468, 4294967570, 18446744073709617412,
  18446744078004584466, 4294967558, 18446744073709617172,
  18446744078004519186, 65798, 4295032852,
  18446744078004519184, 65794, 4295032836,
  18446744078004518928, 258, 65540,
  4294967312, 18446744073709551872, 18446744073709617154,
  18446744078004518918, 22, 276,
  65808, 4295033088, 18446744078004584448,
  4294967298, 18446744073709551620, 18446744073709551634,
  18446744073709551878, 18446744073709617174, 18446744078004519190,
  65814, 4295033108, 18446744078004584720,
  4295033090, 18446744078004584452, 4294967314,
  18446744073709551876, 18446744073709617170, 18446744078004519174,
  65558, 4294967572, 18446744073709617424,
  18446744078004584706, 4295032838, 18446744078004518932,
  274, 65796, 4295032848,
  18446744078004519168, 65538, 4294967300,
  18446744073709551632, 18446744073709551874, 18446744073709617158,
  18446744078004518934, 278, 65812,
  4295033104, 18446744078004584704, 4295032834,
  18446744078004518916, 18, 260,
  65552, 4294967552, 18446744073709617152,
  18446744078004518914, 6, 20,
  272, 65792, 4295032832,
  18446744078004518912, 2], by decide +kernel⟩
theorem T_back : T ^ 2 ^ 127 = T := by
  obtain ⟨L, start, last, step⟩ := T_squares
  have all (i) : i ≤ 127 → T ^ 2 ^ i = ofNat (L.getD i 0) := by
    induction i with
    | zero => exact fun _ => (pow_one T).trans start
    | succ i ih => exact fun h => by rw [pow_succ, pow_mul, ih (by omega), sq, step i h]
  exact (all 127 le_rfl).trans last
theorem T_pow_ell : T ^ ell = 1 := by
  have back := T_back
  have unit : ofNat (2 ^ 126 + 2 ^ 62) * T = 1 := by decide +kernel
  have e : 2 ^ 127 = ell + 1 := by decide +kernel
  rw [e, pow_succ'] at back
  rw [← one_mul (T ^ ell), ← unit, mul_assoc, back]
theorem T_order : orderOf T = ell := orderOf_eq_prime T_pow_ell (by decide)
theorem T_pow_ne (n : ℕ) : T ^ n ≠ 0 := fun h => by
  have : T ^ (n * ell) = 1 := by rw [mul_comm, pow_mul, T_pow_ell, one_pow]
  rw [pow_mul, h, zero_pow (by decide)] at this
  exact absurd this (by decide)
/-- T generates all that is not 0. -/
theorem is_power {a : Gf} (h : a ≠ 0) : ∃ n < ell, T ^ n = a := by
  have inj : Set.InjOn (T ^ ·) (range ell) := by simpa only [coe_range, T_order] using pow_injOn_Iio_orderOf (x := T)
  have all := eq_of_subset_of_card_le (s := (range ell).image (T ^ ·)) (t := univ.erase 0) (fun b hb => by obtain ⟨n, -, rfl⟩ := mem_image.1 hb; simp [T_pow_ne])
    (by rw [card_image_of_injOn inj, card_range, card_erase_of_mem (mem_univ _), card_univ, card_eq]; rfl)
  simpa only [mem_image, mem_range] using all.ge (mem_erase.2 ⟨h, mem_univ a⟩)
theorem pow_ell {a : Gf} (h : a ≠ 0) : a ^ ell = 1 := by obtain ⟨n, -, rfl⟩ := is_power h; rw [← pow_mul, mul_comm, pow_mul, T_pow_ell, one_pow]
instance field : Field Gf :=
  { ring with
    inv := fun a => a ^ (ell - 1)
    div := fun a b => a * b⁻¹
    div_eq_mul_inv := fun _ _ => rfl
    exists_pair_ne := ⟨0, 1, by decide⟩
    mul_inv_cancel := fun a h => by show a * a ^ (ell - 1) = 1; rw [← pow_succ']; exact pow_ell h
    inv_zero := by show (0 : Gf) ^ (ell - 1) = 0; exact zero_pow (by decide)
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }
noncomputable def hom : Gf →+* AdjoinRoot modulus := ⟨⟨⟨ev θ, ev_one⟩, ev_mul root_eq⟩, ev_zero, ev_add⟩
instance : CharP Gf 2 := (hom.charP_iff_charP 2).2 inferInstance
theorem T_root : T ^ 127 = T ^ 63 + 1 := by decide +kernel
/-- An element is the sum of its bits' powers. -/
theorem eq_bits (a : Gf) : a = ∑ b ∈ range 127, if a.bit b then T ^ b else 0 := ev_inj (by
  refine Eq.trans (sum_congr rfl fun b _ => ?_) (map_sum hom _ _).symm
  split_ifs
  · rw [map_pow]; exact congrArg (· ^ b) ev_T.symm
  · exact (map_zero hom).symm)
theorem ofNat_bits (n : ℕ) : ofNat n = ∑ b ∈ range 127, if n.testBit b then T ^ b else 0 :=
  (eq_bits _).trans (sum_congr rfl fun b hb => by rw [bit_ofNat n (mem_range.1 hb)])
/-- The powers under 127 are independent over the bits. -/
theorem apart {b : ℕ → Gf} (bits : ∀ i < 127, b i = 0 ∨ b i = 1) (zero : ∑ i ∈ range 127, T ^ i * b i = 0) : ∀ i < 127, b i = 0 := fun i hi => by
  let n := Nat.ofBits fun i : Fin 127 => decide (b i = 1)
  have bit (i) (hi : i < 127) : n.testBit i = decide (b i = 1) := Nat.testBit_ofBits_lt _ i hi
  have e : ofNat n = 0 := (ofNat_bits n).trans (Eq.trans (sum_congr rfl fun i hi => by
    rw [bit i (mem_range.1 hi)]; rcases bits i (mem_range.1 hi) with e | e <;> simp [e]) zero)
  have := bit_ofNat n hi
  rw [e, bit i hi, show (0 : Gf).bit i = false from Nat.zero_testBit i] at this
  exact (bits i hi).resolve_right (by simpa using this.symm)

/-- T to a power. -/
def exp (t : ZMod ell) : Gf := T ^ t.val
theorem exp_nat (n : ℕ) : exp n = T ^ n := by rw [exp, ZMod.val_natCast, ← T_order, pow_mod_orderOf]
theorem exp_ne (t : ZMod ell) : exp t ≠ 0 := T_pow_ne _
@[simp] theorem exp_zero : exp 0 = 1 := by simp [exp]
theorem exp_add (s t : ZMod ell) : exp (s + t) = exp s * exp t := by rw [exp, exp, exp, ← pow_add, ← exp_nat (_ + _), ← exp_nat]; simp
theorem exp_inj : Injective exp := fun s t h => ZMod.val_injective ell (pow_injOn_Iio_orderOf (x := T) ((ZMod.val_lt s).trans_eq T_order.symm) ((ZMod.val_lt t).trans_eq T_order.symm) h)
theorem exp_mul (n : ℕ) (t : ZMod ell) : exp (n * t) = exp t ^ n := by rw [exp.eq_1 t, ← pow_mul, ← exp_nat]; simp [mul_comm]
open Classical in
/-- The logarithm to base T, 0 at 0. -/
noncomputable def log (a : Gf) : ZMod ell := if h : ∃ t, exp t = a then h.choose else 0
theorem exp_log {a : Gf} (h : a ≠ 0) : exp (log a) = a := by
  have : ∃ t, exp t = a := let ⟨n, _, e⟩ := is_power h; ⟨n, (exp_nat n).trans e⟩
  rw [log, dif_pos this]; exact this.choose_spec
@[simp] theorem log_exp (t : ZMod ell) : log (exp t) = t := exp_inj (exp_log (exp_ne t))
@[simp] theorem log_zero : log 0 = 0 := dif_neg fun ⟨t, e⟩ => exp_ne t e
@[simp] theorem log_one : log 1 = 0 := by rw [← exp_zero, log_exp]
theorem log_mul {a b : Gf} (ha : a ≠ 0) (hb : b ≠ 0) : log (a * b) = log a + log b := exp_inj (by rw [exp_add, exp_log ha, exp_log hb, exp_log (mul_ne_zero ha hb)])
theorem log_pow (a : Gf) (n : ℕ) : log (a ^ n) = n * log a := by
  by_cases h : a = 0
  · cases n <;> simp [h]
  · exact exp_inj (by rw [exp_mul, exp_log h, exp_log (pow_ne_zero n h)])
theorem log_T : log T = 1 := by rw [← log_exp 1]; exact congrArg log (by simpa using (exp_nat 1).symm)
end Gf
end KL
