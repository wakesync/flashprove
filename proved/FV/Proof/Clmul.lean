-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the functions of simd_clmul.rs and clmul_soft.rs do, and that read in KL's field Bf of 2^64 elements. fast/simd_clmul.rs is trusted to do the same. -/
import FV.Gen.Funs
import FV.Ok
import FV.Proof.Carryless
import KL.ExtWord
open Aeneas Aeneas.Std Result fv
open fv.simd_clmul (X)
open FV.Carryless (carryless)
open HashCore (Bf)
namespace FV.Clmul

/-- The vector with the low 128 bits of n. -/
def _root_.fv.simd_clmul.X.ofNat (n : ℕ) : X := ⟨⟨.ofNat 64 n⟩, ⟨.ofNat 64 (n / 2 ^ 64)⟩⟩
def _root_.fv.simd_clmul.X.low (a : X) : BitVec 64 := a.lo.bv
def _root_.fv.simd_clmul.X.high (a : X) : BitVec 64 := a.hi.bv
def _root_.fv.simd_clmul.X.of (a b : BitVec 64) : X := ⟨⟨a⟩, ⟨b⟩⟩
theorem low_of (a b) : (X.of a b).low = a := rfl
theorem high_of (a b) : (X.of a b).high = b := rfl
theorem ofNat_eq (n : ℕ) : X.ofNat n = .of (.ofNat 64 n) (.ofNat 64 (n / 2 ^ 64)) := rfl

def bf (w : BitVec 64) : Bf := ⟨⟨w⟩⟩
theorem bf_xor (a b : BitVec 64) : bf (a ^^^ b) = bf a + bf b := rfl
theorem bf_ofNat (n : ℕ) : bf (.ofNat 64 n) = .ofNat n := rfl
theorem toNat_bf (w : BitVec 64) : (bf w).toNat = w.toNat := rfl

def lo (a : X) : Bf := bf a.low
def hi (a : X) : Bf := bf a.high
/-- What ext::reduce makes of a vector. It is additive on all vectors and right on products, so sums need no invariant. -/
def red (a : X) : Bf :=
  let h := a.high ^^^ (a.high >>> 60 ^^^ a.high >>> 61); let h := h ^^^ h <<< 1; bf (a.low ^^^ (h ^^^ h <<< 3))
def plus (a b : X) : X := .of (a.low ^^^ b.low) (a.high ^^^ b.high)
def wide (a b : Bf) : X := .ofNat (carryless a.toNat b.toNat 64)
def pair (a b : Bf) : X := .of a.v.toBitVec b.v.toBitVec

@[simp] theorem lo_plus (a b : X) : lo (plus a b) = lo a + lo b := rfl
@[simp] theorem hi_plus (a b : X) : hi (plus a b) = hi a + hi b := rfl
@[simp] theorem lo_pair (a b : Bf) : lo (pair a b) = a := rfl
@[simp] theorem hi_pair (a b : Bf) : hi (pair a b) = b := rfl
theorem lo_ofNat (n : ℕ) : lo (.ofNat n) = .ofNat n := rfl
theorem hi_ofNat (n : ℕ) : hi (.ofNat n) = .ofNat (n / 2 ^ 64) := rfl
@[simp] theorem red_zero : red (.ofNat 0) = 0 := by decide +kernel

@[simp] theorem red_plus (a b : X) : red (plus a b) = red a + red b := by
  simp only [red, plus, low_of, high_of, BitVec.shiftLeft_xor_distrib, BitVec.ushiftRight_xor_distrib, bf_xor]; abel

theorem ofNat_xor (a b : ℕ) : X.ofNat (a ^^^ b) = plus (.ofNat a) (.ofNat b) := by
  simp only [ofNat_eq, low_of, high_of, plus, Nat.xor_div_two_pow, BitVec.ofNat_xor]

open Quick.Clmul HashCore.BinWord in
theorem red_ofNat {n : ℕ} (h : n < 2 ^ 127) : (red (.ofNat n)).toB = pv n := by
  have top : (X.ofNat n).high >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by
    simp only [ofNat_eq, low_of, high_of, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega)
  have whole : 2 ^ 64 * (X.ofNat n).high.toNat + (X.ofNat n).low.toNat = n := by simp only [ofNat_eq, low_of, high_of, BitVec.toNat_ofNat]; omega
  generalize X.ofNat n = a at top whole
  have same : red a = ⟨Bf.Wd.red ⟨⟨a.low⟩, ⟨a.high⟩⟩⟩ := by
    show _ = (let h := a.high ^^^ a.high >>> 60 ^^^ a.high >>> 61 ^^^ a.high >>> 63; bf (a.low ^^^ h ^^^ h <<< 1 ^^^ h <<< 3 ^^^ h <<< 4))
    simp only [red, top, BitVec.xor_zero, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add, Nat.reduceAdd, bf_xor]; abel
  rw [same, ← whole]
  exact (val_red _).trans (wv_pv _)

open Quick.Clmul Hz.Fields in
@[simp] theorem red_wide (a b : Bf) : red (wide a b) = a * b := by
  have key : ∀ n ≤ 64, (red (.ofNat (carryless a.toNat b.toNat n))).toB = a.toB * ∑ i ∈ Finset.range n, if b.toNat.testBit i then t ^ i else 0 := by
    intro n
    induction n with
    | zero => simp [carryless, Bf.toB_zero]
    | succ n ih =>
      intro h
      rw [carryless, ofNat_xor, red_plus, Bf.toB_add, ih (by omega), Finset.sum_range_succ, mul_add]
      congr 1
      split
      · have small : 2 ^ n * a.toNat < 2 ^ 63 * 2 ^ 64 := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right two_pos (by omega)) a.v_lt (by decide)
        rw [Nat.shiftLeft_eq, mul_comm a.toNat, red_ofNat (by omega), pv_shift, pv_val a.toNat a.v_lt, mul_comm]; rfl
      · simp [Bf.toB_zero]
  exact Bf.toB_injective ((key 64 le_rfl).trans (Bf.toB_mul a b).symm)

theorem eq_ofNat {x : Result X} {n : ℕ} (h : x ⦃ r => r.lo.val = n % 2 ^ 64 ∧ r.hi.val = n / 2 ^ 64 % 2 ^ 64 ⦄) : x = ok (.ofNat n) := by
  obtain ⟨⟨a, b⟩, rfl, p, q⟩ := WP.spec_imp_exists h
  exact congrArg ok (congrArg₂ X.mk (UScalar.eq_of_val_eq p) (UScalar.eq_of_val_eq q))

theorem load_eq (n : U128) : simd_clmul.load n = ok (.ofNat n.val) := eq_ofNat <| by
  unfold simd_clmul.load; step*; simp_all [UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow]
open Tie in
theorem store_spec (a : X) : simd_clmul.store a ⦃ r => r.val = a.lo.val + 2 ^ 64 * a.hi.val ⦄ok := by
  simp only [simd_clmul.store, lift, bind_tc_ok]
  ob o_shl _ _ => i ⟨-, h⟩
  refine ospec_mono (o_add _ _) fun r e => ?_
  have : a.hi.val < 2 ^ 64 := a.hi.bv.isLt
  rw [e, h]; simp [Nat.shiftLeft_eq]; omega
theorem left_eq (N : I32) (a : X) (h : 0 ≤ N.val ∧ N.val.toNat < 64) : simd_clmul.left N a = ok (.of (a.low <<< N.val.toNat) (a.high <<< N.val.toNat)) := by
  have e (x : U64) : x <<< N = ok (⟨x.bv <<< N.val.toNat⟩ : U64) := (if_pos h.1).trans (if_pos h.2)
  simp only [simd_clmul.left, e, bind_tc_ok]; rfl
theorem right_eq (N : I32) (a : X) (h : 0 ≤ N.val ∧ N.val.toNat < 64) : simd_clmul.right N a = ok (.of (a.low >>> N.val.toNat) (a.high >>> N.val.toNat)) := by
  have e (x : U64) : x >>> N = ok (⟨x.bv >>> N.val.toNat⟩ : U64) := (if_pos h.1).trans (if_pos h.2)
  simp only [simd_clmul.right, e, bind_tc_ok]; rfl

@[step] theorem half_spec (a b : U64) : clmul_soft.half a b ⦃ r => r.val = Carryless.half a.val b.val ⦄ := by
  have size : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  simp only [clmul_soft.half, lift, bind_tc_ok, WP.spec_ok, UScalar.val_xor, UScalar.val_and, core.num.U64.wrapping_mul_val_eq, size, UScalar.ofNatCore_val_eq, Carryless.half, Nat.reduceShiftLeft]
theorem product_eq (a b : U64) : (do let (lo, hi) ← clmul_soft.product a b; ok ⟨lo, hi⟩) = ok (X.ofNat (carryless a.val b.val 64)) := eq_ofNat <| by
  simp only [clmul_soft.product, lift, bind_tc_ok, bind_assoc]
  step as ⟨c, hc, _⟩; step as ⟨d, hd, _⟩; step as ⟨l, hl⟩; step as ⟨h, hh⟩; step as ⟨m, hm⟩; step as ⟨u, hu, _⟩; step as ⟨v, hv, _⟩
  simp only [UScalar.val_xor] at hm
  rw [Carryless.karatsuba (a := a.val) a.bv.isLt, ← hc, ← hd, ← hl, ← hh, ← hm, ← UScalar.val_xor m, ← UScalar.val_xor (m ^^^ l)]
  generalize m ^^^ l ^^^ h = w at hu hv
  have : l.val < 2 ^ 64 := l.bv.isLt
  have : h.val < 2 ^ 64 := h.bv.isLt
  have : w.val < 2 ^ 64 := w.bv.isLt
  rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]] at hu
  simp only [UScalar.val_xor, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]
  constructor
  · rw [← Nat.xor_zero (l.val ^^^ u.val)]; refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> omega
  · rw [Nat.xor_comm h.val, ← Nat.zero_xor v.val]; refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> omega
theorem word_eq (a : X) (k : U32) : simd_clmul.word a k = ok (if k.val.testBit 0 then a.hi else a.lo) := by
  obtain ⟨j, e, h⟩ := WP.spec_imp_exists (UScalar.rem_spec k (y := 2#u32) (by decide))
  have : j = 1#u32 ↔ k.val % 2 = 1 := by scalar_tac
  simp only [simd_clmul.word, e, bind_tc_ok, this, Nat.testBit_zero, decide_eq_true_eq, apply_ite ok]

theorem xor_eq (a b : X) : simd_clmul.xor a b = ok (plus a b) := by simp only [simd_clmul.xor, lift, bind_tc_ok]; rfl
theorem lows_eq (a b : X) : simd_clmul.lows a b = ok (pair (lo a) (lo b)) := rfl
theorem highs_eq (a b : X) : simd_clmul.highs a b = ok (pair (hi a) (hi b)) := rfl
theorem clmul_eq (w : I32) (a b : X) : simd_clmul.clmul w a b =
    ok (wide (if (IScalar.hcast .U32 w).val.testBit 0 then hi a else lo a) (if (IScalar.hcast .U32 w).val.testBit 4 then hi b else lo b)) := by
  simp only [simd_clmul.clmul, lift, bind_tc_ok]
  generalize IScalar.hcast .U32 w = k
  have e : k >>> 4#u32 = ok (⟨k.bv >>> 4⟩ : U32) := rfl
  have bit : (⟨k.bv >>> 4⟩ : U32).val.testBit 0 = k.val.testBit 4 := Nat.testBit_shiftRight (i := 4) (j := 0) k.val
  simp only [e, word_eq, bit, product_eq, bind_tc_ok, wide]
  refine congrArg₂ (fun x y => ok (X.ofNat (carryless x y 64))) ?_ ?_ <;> split <;> rfl
theorem clmul_0 (a b : X) : simd_clmul.clmul 0#i32 a b = ok (wide (lo a) (lo b)) := by rw [clmul_eq, if_neg (by decide), if_neg (by decide)]
theorem clmul_1 (a b : X) : simd_clmul.clmul 1#i32 a b = ok (wide (hi a) (lo b)) := by rw [clmul_eq, if_pos (by decide), if_neg (by decide)]
theorem clmul_16 (a b : X) : simd_clmul.clmul 16#i32 a b = ok (wide (lo a) (hi b)) := by rw [clmul_eq, if_neg (by decide), if_pos (by decide)]
theorem clmul_17 (a b : X) : simd_clmul.clmul 17#i32 a b = ok (wide (hi a) (hi b)) := by rw [clmul_eq, if_pos (by decide), if_pos (by decide)]

end FV.Clmul
