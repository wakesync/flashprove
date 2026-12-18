-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- third.rs computes in the field KL.Gf, and modulo KL.ell. -/
import FV.Gen.Funs
import FV.Proof.Windows
import FV.Proof.Field
import KL.ThirdClmul
import KL.ThirdField
open Aeneas Aeneas.Std Result fv Tie FV.Clmul
open fv.simd_clmul (X)
open FV.Carryless (carryless)
open HashCore (Bf)
open KL (Gf ell)
open KL.Gf (T)
open KL.Clmul (pv pv_xor pv_split pv_shift pv_bits pv_zero)
namespace FV.Third

/-- A word's polynomial, at T. -/
def w (a : Bf) : Gf := pv T a.toNat
def v (a : X) : Gf := w (lo a) + T ^ 64 * w (hi a)
def g (a : third.G) : Gf := v a.x
def sum (s : third.Sum) : Gf := v s.low + T ^ 64 * v s.middle + T ^ 128 * v s.high
def l (a : third.L) : ZMod ell := a.word.val

theorem w_add (a b : Bf) : w (a + b) = w a + w b := (congrArg (pv T) (UInt64.toNat_xor a.v b.v)).trans (pv_xor ..)
theorem w_ofNat (n : ℕ) : w (.ofNat n) = pv T (n % 2 ^ 64) := congrArg _ UInt64.toNat_ofNat'
theorem v_plus (a b : X) : v (plus a b) = v a + v b := by simp only [v, lo_plus, hi_plus, w_add]; ring
theorem v_ofNat {n : ℕ} (h : n < 2 ^ 128) : v (.ofNat n) = pv T n := by
  rw [v, lo_ofNat, hi_ofNat, w_ofNat, w_ofNat, add_comm, ← pv_split _ _ _ _ (Nat.mod_lt _ (by decide))]; congr 1; omega
theorem pv_low (n : ℕ) : pv T (n % 2 ^ 127) = .ofNat n := (pv_bits ..).trans (Gf.ofNat_bits n).symm

theorem v_wide (a b : Bf) : v (wide a b) = w a * w b := by
  have key : ∀ n ≤ 64, v (.ofNat (carryless a.toNat b.toNat n)) = w a * ∑ i ∈ Finset.range n, if b.toNat.testBit i then T ^ i else 0 := by
    intro n
    induction n with
    | zero => simp [carryless, v_ofNat, pv_zero]
    | succ n ih =>
      intro h
      rw [carryless, ofNat_xor, v_plus, ih (by omega), Finset.sum_range_succ, mul_add]
      congr 1
      split
      · have small : 2 ^ n * a.toNat < 2 ^ 63 * 2 ^ 64 := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right two_pos (by omega)) a.v_lt (by decide)
        rw [Nat.shiftLeft_eq, mul_comm a.toNat, v_ofNat (by omega), pv_shift, mul_comm]; rfl
      · simp [v_ofNat, pv_zero]
  rw [wide, key 64 le_rfl, ← pv_bits, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 from b.v_lt)]; rfl

def up (a : Bf) : Bf := bf (a.v.toBitVec <<< 1)
def top (a : Bf) : Bf := bf (a.v.toBitVec >>> 63)
theorem up_eq (a : X) : simd_clmul.left 1#i32 a = ok (pair (up (lo a)) (up (hi a))) := left_eq _ _ (by decide)
theorem top_eq (a : X) : simd_clmul.right 63#i32 a = ok (pair (top (lo a)) (top (hi a))) := right_eq _ _ (by decide)
theorem w_up (a : Bf) : w (up a) = T * w a - T ^ 64 * w (top a) := by
  rw [eq_sub_iff_add_eq, add_comm, w, w, w, ← pv_split _ _ _ _ (show (up a).toNat < 2 ^ 64 from (up a).v_lt)]
  refine .trans ?_ ((pv_shift T 1 _).trans (congrArg (· * _) (pow_one T)))
  have := a.v.toBitVec.isLt
  refine congrArg _ (?_ : _ = 2 * a.v.toBitVec.toNat)
  simp only [up, top, toNat_bf, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

local macro "run" : tactic => `(tactic| simp only [load_eq, xor_eq, lows_eq, highs_eq, up_eq, top_eq, clmul_0, clmul_1, clmul_16, clmul_17, lift, bind_tc_ok, ospec_ok])

theorem sum_of_spec (c) : third.Sum.of c ⦃ s => sum s = g c ⦄ok := by unfold third.Sum.of; run; simp [sum, g, v_ofNat, pv_zero]
theorem value_spec (s) : third.Sum.value s ⦃ r => g r = sum s ⦄ok := by
  unfold third.Sum.value; run
  simp only [g, sum, v, lo_plus, hi_plus, lo_pair, hi_pair, lo_ofNat, hi_ofNat, w_add, w_up, w_ofNat, UScalar.ofNatCore_val_eq, Nat.zero_div, Nat.zero_mod, pv_zero]
  simp only [show Bf.ofNat 0 = 0 from rfl, add_zero]
  linear_combination -T * (w (lo s.high) + w (hi s.middle) + w (top (hi s.high)) + (1 + T ^ 64) * w (hi s.high)) * Gf.T_root
theorem fold_spec (a b) : third.G.Insts.FvWindowsFold.fold a b ⦃ r => v r = v a + T ^ 64 * v b ⦄ok := by
  unfold third.G.Insts.FvWindowsFold.fold; run
  ob value_spec _ => r h; oend; simpa [g, sum, v_ofNat, pv_zero] using h
theorem folds : Windows.Folds T (T ^ 64) third.G.Insts.FvWindowsFold := fun a b _ => fold_spec a b
theorem raised (a) : third.G.Insts.FvWindowsFold.fold (.ofNat (0#u128).val) a ⦃ r => v r = T ^ 64 * v a ⦄ok :=
  ospec_mono (fold_spec _ a) fun _ h => by simpa [v_ofNat, pv_zero] using h
theorem sum_plus_spec (s a b) : third.Sum.plus s a b ⦃ r => sum r = sum s + g a * g b ⦄ok := by
  unfold third.Sum.plus
  ob o_any _ => _ -; split <;> run
  · ob raised _ => _ h; ob Windows.product_spec folds h _ => p (e : v p = g a * g b); oend; simp only [sum, v_plus, e]; ring
  · simp only [sum, v_plus, v_wide]; simp only [g, v]; ring

theorem rem_spec (n : U128) : (n % 170141183460469231731687303715884105728#u128) ⦃ m => m.val = n.val % 2 ^ 127 ⦄ok :=
  ospec_mono (o_rem _ _) fun _ h => by rw [h.2, UScalar.ofNatCore_val_eq]; norm_num
theorem of_spec (n : U128) : third.G.of n ⦃ r => g r = .ofNat n.val ⦄ok := by
  unfold third.G.of
  ob rem_spec _ => m h
  run; rw [g, v_ofNat (Field.lt128 m), h, pv_low]
theorem plus_spec (a c) : third.G.plus a c ⦃ r => g r = g a + g c ⦄ok := by unfold third.G.plus; run; exact v_plus ..
theorem times_plus_spec (a b c) : third.G.times_plus a b c ⦃ r => g r = g a * g b + g c ⦄ok := by
  unfold third.G.times_plus
  ob sum_of_spec _ => s hs; ob sum_plus_spec _ _ _ => t ht
  exact ospec_mono (value_spec _) fun r h => by rw [h, ht, hs, add_comm]
theorem factor_spec (s n) : third.G.factor s n ⦃ f => Windows.Is T (T ^ 64) f (g s) ⦄ok := by
  unfold third.G.factor; run; exact ospec_bind (raised _) fun _ h => Windows.prepare_spec folds h n
theorem scaled_spec {f s} (h : Windows.Is T (T ^ 64) f s) (a) : third.G.scaled a f ⦃ r => g r = s * g a ⦄ok := by
  unfold third.G.scaled; split
  · oend; rw [show s = 1 from h, one_mul]
  · run; exact ospec_mono (times_plus_spec _ _ _) fun _ e => by rw [e, ← h.1, mul_comm]; simp [g, v_ofNat, pv_zero]; exact .inl rfl
  · ob Windows.short_spec folds h _ => r e; oend; exact e
  · ob Windows.long_spec folds h _ => r e; oend; exact e

theorem stored (a : X) : simd_clmul.store a ⦃ n => pv T n.val = v a ⦄ok := ospec_mono (store_spec a) fun _ h =>
  (congrArg _ (h.trans (add_comm ..))).trans ((pv_split T 64 (hi a).toNat _ (lo a).v_lt).trans (add_comm ..))

theorem number_spec (a) : third.G.number a ⦃ r => r.val = (g a).toNat ⦄ok := by
  unfold third.G.number
  ob stored _ => n hn; ob rem_spec _ => m hm; ob o_div _ _ => b ⟨-, hb⟩
  ob o_mul _ _ => c hc; oend
  simp only [UScalar.ofNatCore_val_eq] at hb hc
  replace hc : c.val = b.val * (2 ^ 63 * 1 + 1) := by omega
  have := Field.lt128 n
  have small : m.val ^^^ c.val < 2 ^ 127 := Nat.xor_lt_two_pow (by omega) (by omega)
  suffices g a = .ofNat (m.val ^^^ c.val) by rw [this, Gf.toNat_ofNat, Nat.mod_eq_of_lt small]; simp
  rw [← pv_low, Nat.mod_eq_of_lt small, pv_xor, g, ← hn, show n.val = 2 ^ 127 * b.val + m.val by omega, pv_split _ _ _ _ (by omega), hc, add_comm]
  obtain e | e : b.val = 0 ∨ b.val = 1 := by omega
  · simp [e, pv_zero]
  · rw [e, one_mul, pv_split _ _ _ _ (by decide), KL.Clmul.pv_bit T le_rfl, Gf.T_root]; simp

/-! ## Logarithms -/

theorem log_times_plus_spec (a b c) : third.L.times_plus a b c ⦃ r => l r = l a * l b + l c ⦄ok := by
  unfold third.L.times_plus
  step as ⟨x, y, h⟩
  ob Field.reduce_spec (R := ZMod ell) (by decide +kernel) _ _ => r hr
  oend; simp only [l, hr]; exact_mod_cast congrArg (Nat.cast (R := ZMod ell)) h
theorem minus_spec (a b) : third.L.minus a b ⦃ r => l r = l a - l b ⦄ok :=
  ospec_mono (log_times_plus_spec _ _ _) fun r h => by
    rw [h, show l ⟨170141183460469231731687303715884105726#u128⟩ = -1 by decide +kernel]; ring
theorem log_number_spec (a) : third.L.number a ⦃ r => r.val = (l a).val ⦄ok := by
  unfold third.L.number
  ob rem_spec _ => m hm; ob o_div _ _ => b ⟨-, hb⟩; ob o_add _ _ => x hx
  have := Field.lt128 a.word
  rw [l, ZMod.val_natCast, ell]; simp only [UScalar.ofNatCore_val_eq] at hb
  split <;> rename_i c <;> simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq] at c
  · oend; omega
  · exact ospec_mono (o_sub _ _) fun r h => by simp only [UScalar.ofNatCore_val_eq] at h; omega
end FV.Third
