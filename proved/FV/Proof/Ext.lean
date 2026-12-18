-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- ext.rs computes in the field KL.Ef (= KL.E). The meaning of a Rust element a is a.val. -/
import FV.Gen.Funs
import FV.Proof.Windows
import KL.Bin
open Aeneas Aeneas.Std Result fv Tie FV.Clmul
open fv.simd_clmul (X)
open HashCore (Bf)
open KL (Ef)
open KL.Bin (word)

def fv.ext.E.val (a : ext.E) : Ef := ⟨lo a.x, hi a.x⟩
def fv.ext.Total.val (s : ext.Total) : Ef := ⟨red s.low + Ef.wrap * red s.high, red s.middle + red s.high⟩

namespace FV.Ext

/-- The element with the low 128 bits of n. -/
def ofNat (n : ℕ) : Ef := ⟨.ofNat n, .ofNat (n / 2 ^ 64)⟩
def toNat (a : Ef) : ℕ := a.c0.toNat + 2 ^ 64 * a.c1.toNat
/-- The coin of a string's number: its words are those of Made.ext. -/
def coinOf (n : ℕ) : Ef := .of fun h => .ofNat (KL.extWord n h)

instance : Inhabited ext.E := ⟨⟨.of 0 0⟩⟩
@[simp] theorem val_default : (default : ext.E).val = 0 := rfl
theorem val_injective : Function.Injective ext.E.val := fun a b h =>
  congrArg (fun e : Ef => (⟨pair e.c0 e.c1⟩ : ext.E)) h
theorem sub_eq_add (a b : Ef) : a - b = a + b := rfl

theorem toNat_ofNat64 (n : ℕ) : (Bf.ofNat n).toNat = n % 2 ^ 64 := UInt64.toNat_ofNat'
theorem ofNat64_congr {a b : ℕ} (h : a % 2 ^ 64 = b % 2 ^ 64) : Bf.ofNat a = .ofNat b :=
  Bf.ext_v ((toNat_ofNat64 a).trans (h.trans (toNat_ofNat64 b).symm))
theorem ofNat64_toNat (a : Bf) : Bf.ofNat a.toNat = a := Bf.ext_v ((toNat_ofNat64 _).trans (Nat.mod_eq_of_lt a.v_lt))
theorem ofNat64_zero : Bf.ofNat 0 = 0 := rfl
theorem lt64 (a : Bf) : a.toNat < 2 ^ 64 := a.v_lt
@[simp] theorem ofNat_toNat (a : Ef) : ofNat (toNat a) = a := by
  have := lt64 a.c0
  ext1 <;> refine .trans (ofNat64_congr ?_) (ofNat64_toNat _) <;> unfold toNat <;> omega
@[simp] theorem toNat_ofNat (n : ℕ) : toNat (ofNat n) = n % 2 ^ 128 := by simp only [toNat, ofNat, toNat_ofNat64]; omega
theorem ofNat_small {n : ℕ} (h : n < 2 ^ 64) : ofNat n = word n := by rw [ofNat, Nat.div_eq_of_lt h]; rfl
theorem ofNat_xor (a b : ℕ) : ofNat (a ^^^ b) = ofNat a + ofNat b := congrArg (fun x => ext.E.val ⟨x⟩) (Clmul.ofNat_xor a b)
/-- The form in which Bin.ext joins two words. -/
theorem mk_words (a b : ℕ) : (⟨.ofNat a, .ofNat b⟩ : Ef) = word a + KL.Bin.y * word b := by
  ext1 <;> simp [word, KL.Bin.y, Ef.Y, Ef.ofB, Ef.mul_def, Ef.add_def]

theorem reduce_eq (a b : X) : ext.reduce a b = ok (pair (red a) (red b)) := by
  simp (disch := decide) only [ext.reduce, ext.E.Insts.FvWindowsFold.fold, highs_eq, lows_eq, xor_eq, left_eq, right_eq, bind_tc_ok]; rfl
theorem widen_val (w : U64) : (UScalar.cast .U128 w).val = w.val := by simp

/-- Runs the intrinsics. -/
local macro "run" : tactic => `(tactic| simp only [reduce_eq, load_eq, xor_eq, lows_eq, highs_eq, clmul_0, clmul_1, clmul_16, clmul_17,
  lift, widen_val, bind_tc_ok, ospec_ok])
/-- Compares both coefficients. -/
local macro "coords" : tactic => `(tactic| (ext1 <;> simp [ext.E.val, ext.Total.val, Ef.mul_def, Ef.add_def, Ef.zero_def, Ef.ofB, Ef.Y, word, lo_ofNat] <;> ring))

@[step] theorem total_zero_spec : ext.Total.zero ⦃ r => r.val = 0 ⦄ok := by unfold ext.Total.zero; run; coords
@[step] theorem total_value_spec (s : ext.Total) : s.value ⦃ r => r.val = s.val ⦄ok := by
  unfold ext.Total.value; run
  ob o_shl _ _ => i ⟨-, h⟩
  have e : Ef.wrap = .ofNat i.val := by rw [h]; rfl
  oend; ext1 <;> simp [ext.E.val, ext.Total.val, lo_ofNat, e, mul_comm]

noncomputable def x : Ef := Ef.ofBHom (.ofNat 2)
open Hz.Fields in
theorem x_laws : (∀ a : Bf, KL.Clmul.pv x a.toNat = Ef.ofBHom a) ∧ x ^ 64 = x ^ 4 + x ^ 3 + x + 1 := by
  let f : Bf →+* B := ⟨⟨⟨Bf.toB, Bf.toB_one⟩, Bf.toB_mul⟩, Bf.toB_zero, Bf.toB_add⟩
  have two : f (.ofNat 2) = t := (Quick.Clmul.pv_val 2 (by decide)).symm.trans (by simp [Quick.Clmul.pv, Nat.ofDigits])
  have root : (Bf.ofNat 2) ^ 64 = .ofNat 2 ^ 4 + .ofNat 2 ^ 3 + .ofNat 2 + 1 := Bf.toB_injective (show f _ = f _ by simp only [map_pow, map_add, map_one, two, t64])
  refine ⟨fun a => ?_, by simpa only [x, map_pow, map_add, map_one] using congrArg Ef.ofBHom root⟩
  have bits : a = ∑ i ∈ Finset.range 64, if a.toNat.testBit i then .ofNat 2 ^ i else 0 :=
    Bf.toB_injective (show f _ = f _ by simp only [map_sum, apply_ite f, map_pow, map_zero, two]; rfl)
  rw [← Nat.mod_eq_of_lt (lt64 a), KL.Clmul.pv_bits]
  simpa only [x, map_sum, apply_ite Ef.ofBHom, map_pow, map_zero] using congrArg Ef.ofBHom bits.symm
theorem val_eq (a : X) : Windows.val x Ef.Y a = ext.E.val ⟨a⟩ := (congrArg₂ (· + _ * ·) (x_laws.1 (lo a)) (x_laws.1 (hi a))).trans (show Ef.ofB _ + _ * Ef.ofB _ = _ by coords)
open Windows in
theorem folds : Folds x Ef.Y ext.E.Insts.FvWindowsFold := fun a b h => by
  simp only [ext.E.Insts.FvWindowsFold.fold, Shifts.left (K := 1#i32) (Q := 63#i32) (k := 1) (by decide), Shifts.left (K := 3#i32) (Q := 61#i32) (k := 3) (by decide), xor_eq, bind_tc_ok, ospec_ok,
    val_plus, ((h.mono (by decide)).plus (h.up 1)).val_up _ _ (k := 3) le_rfl, h.val_up _ _ (k := 1) (by decide), x_laws.2]; ring
@[simp] theorem red_pair (a : Bf) : red (pair a (.ofNat 0)) = a := by simp [red, pair, low_of, high_of, bf, Bf.ofNat]
theorem times_y_spec (a : ext.E) : a.times_y ⦃ r => Windows.val x Ef.Y r = Ef.Y * Windows.val x Ef.Y a.x ⦄ok := by
  unfold ext.E.times_y; run
  ob total_value_spec _ => e h; oend; rw [val_eq, val_eq, h]; ext1 <;> simp [ext.E.val, ext.Total.val, Ef.mul_def, Ef.Y, lo_ofNat, hi_ofNat]
@[step] theorem total_plus_spec (s : ext.Total) (a b : ext.E) : s.plus a b ⦃ r => r.val = s.val + a.val * b.val ⦄ok := by
  unfold ext.Total.plus
  ob o_any _ => _ -; split
  · ob times_y_spec _ => _ h; ob Windows.product_spec folds h _ => p e; simp only [val_eq] at e
    run; rw [← e]; ext1 <;> simp [ext.E.val, ext.Total.val, Ef.add_def, lo_ofNat, hi_ofNat] <;> ring
  · run; coords

@[step] theorem add_spec (a b : ext.E) : ext.E.Insts.CoreOpsArithAddEE.add a b ⦃ r => r.val = a.val + b.val ⦄ok := by
  unfold ext.E.Insts.CoreOpsArithAddEE.add; run; rfl
@[step] theorem sub_spec (a b : ext.E) : ext.E.Insts.CoreOpsArithSubEE.sub a b ⦃ r => r.val = a.val - b.val ⦄ok := add_spec a b
@[step] theorem mul_spec (a b : ext.E) : ext.E.Insts.CoreOpsArithMulEE.mul a b ⦃ r => r.val = a.val * b.val ⦄ok := by
  unfold ext.E.Insts.CoreOpsArithMulEE.mul; step*

@[step] theorem of_spec (n : U128) : ext.E.of n ⦃ r => r.val = ofNat n.val ⦄ok := by unfold ext.E.of; run; rfl
@[step] theorem bits_spec (a : ext.E) : a.bits ⦃ r => r.val = toNat a.val ⦄ok := store_spec a.x
@[step] theorem of_word_spec (w : U64) : ext.E.of_word w ⦃ r => r.val = word w.val ⦄ok := by
  unfold ext.E.of_word; run
  exact ospec_mono (of_spec _) fun r h => by rw [h, widen_val]; exact ofNat_small w.bv.isLt
@[step] theorem of_words_spec (a b : U64) : ext.E.of_words a b ⦃ r => r.val = ⟨.ofNat a.val, .ofNat b.val⟩ ⦄ok := by
  unfold ext.E.of_words; run; rfl
@[step] theorem low_spec (a : ext.E) : a.low ⦃ r => r.val = a.val.c0.toNat ⦄ok := by
  unfold ext.E.low
  ob bits_spec a => n h
  have := lt64 a.val.c0
  oend; simp only [UScalar.cast_val_eq, h, toNat, UScalarTy.numBits]; omega
@[step] theorem high_spec (a : ext.E) : a.high ⦃ r => r.val = a.val.c1.toNat ⦄ok := by
  unfold ext.E.high
  ob bits_spec a => n h
  ob o_shr _ _ => m ⟨-, k⟩
  have := lt64 a.val.c0; have := lt64 a.val.c1
  replace k : m.val = n.val >>> 64 := k
  oend; simp only [UScalar.cast_val_eq, h, k, toNat, UScalarTy.numBits]; omega
@[step] theorem zero_spec : ext.E.zero ⦃ r => r.val = 0 ⦄ok := of_spec _
@[step] theorem one_spec : ext.E.one ⦃ r => r.val = 1 ⦄ok := of_spec _
@[step] theorem y_spec : ext.E.y ⦃ r => r.val = KL.Bin.y ⦄ok := of_words_spec _ _
@[step] theorem count_spec (n : U64) : ext.E.count n ⦃ r => r.val = (n.val : Ef) ⦄ok := by
  unfold ext.E.count
  ob o_rem _ _ => m ⟨-, k⟩
  replace k : m.val = n.val % 2 := k
  refine ospec_mono (of_word_spec m) fun r h => ?_
  rw [h, k, CharP.cast_eq_mod Ef 2 n.val]
  rcases Nat.mod_two_eq_zero_or_one n.val with e | e <;> rw [e]
  exacts [Nat.cast_zero.symm, Nat.cast_one.symm]
@[step] theorem equals_spec (a b : ext.E) : a.equals b ⦃ r => r = true ↔ a.val = b.val ⦄ok := by
  unfold ext.E.equals
  ob bits_spec a => m h
  ob bits_spec b => n k
  oend; rw [decide_eq_true_iff]
  exact ⟨fun e => by rw [← ofNat_toNat a.val, ← h, e, k, ofNat_toNat], fun e => UScalar.eq_of_val_eq (by rw [h, k, e])⟩
@[step] theorem coin_of_spec (n : U128) : ext.E.coin_of n ⦃ r => r.val = coinOf n.val ⦄ok := by
  unfold ext.E.coin_of; run
  ob o_shl _ _ => i ⟨-, h⟩
  replace h : i.val = 2 ^ 127 := h
  refine ospec_mono (of_spec _) fun r k => ?_
  have lt : n.val < 2 ^ 128 := n.bv.isLt
  have low : (n.val ||| 2 ^ 127) % 2 ^ 127 = n.val % 2 ^ 127 := by rw [Nat.or_mod_two_pow, Nat.mod_self, Nat.or_zero]
  have top : (n.val ||| 2 ^ 127) / 2 ^ 127 = 1 := by
    rw [Nat.or_div_two_pow]
    obtain e | e : n.val / 2 ^ 127 = 0 ∨ n.val / 2 ^ 127 = 1 := by omega
    all_goals rw [e]; rfl
  rw [k, UScalar.val_or, h]
  ext1 <;> apply ofNat64_congr <;> simp only [KL.extWord, KL.extTop, if_true, zero_ne_one, if_false] <;> omega
theorem coinOf_mod (n : ℕ) : coinOf (n % 2 ^ 128) = coinOf n := by
  ext1 <;> apply ofNat64_congr <;> simp only [KL.extWord, KL.extTop, if_true, zero_ne_one, if_false] <;> omega

theorem factor_spec (s : ext.E) (n) : s.factor n ⦃ f => Windows.Is x Ef.Y f s.val ⦄ok :=
  ospec_bind (times_y_spec s) fun _ h => val_eq _ ▸ Windows.prepare_spec folds h n
theorem scaled_spec {f} {s : Ef} (h : Windows.Is x Ef.Y f s) (a : ext.E) : a.scaled f ⦃ r => r.val = s * a.val ⦄ok := by
  unfold ext.E.scaled; split
  · oend; rw [show s = 1 from h, one_mul]
  · simp only [Windows.Is, val_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h0, h1⟩ := Ef.mk.inj h
    run; rw [h0, h1]; coords
  · ob Windows.short_spec folds h _ => r e; oend; rwa [val_eq, val_eq] at e
  · ob Windows.long_spec folds h _ => r e; oend; rwa [val_eq, val_eq] at e
@[step] theorem square_spec (a : ext.E) : a.square ⦃ r => r.val = a.val ^ 2 ⦄ok := by
  unfold ext.E.square; run
  refine ospec_mono (total_value_spec _) fun r h => ?_
  rw [h, sq]; ext1 <;> simp [ext.E.val, ext.Total.val, Ef.mul_def, mul_comm, CharTwo.add_self_eq_zero]
@[step] theorem pow_spec (a : ext.E) (e : U128) : a.pow e ⦃ r => r.val = a.val ^ e.val ⦄ok := by
  unfold ext.E.pow ext.E.pow_loop
  ob one_spec => one h
  refine loop_inv (fun (r, b, n) => r.val * b.val ^ n.val = a.val ^ e.val) (by simp [h]) ?_
  rintro ⟨r, b, n⟩ (inv : r.val * b.val ^ n.val = _)
  unfold ext.E.pow_loop.body; dsimp only
  split
  · ob o_rem _ _ => m ⟨-, hm⟩
    replace hm : m.val = n.val % 2 := hm
    refine ospec_bind (P := fun r' => r'.val = r.val * b.val ^ (n.val % 2)) ?_ fun r' hr => ?_
    · split
      · rw [show n.val % 2 = 1 by scalar_tac, pow_one]; exact mul_spec _ _
      · rw [show n.val % 2 = 0 by scalar_tac]; simp
    ob square_spec _ => b' hb
    ob o_div _ _ => n' ⟨-, hn⟩
    replace hn : n'.val = n.val / 2 := hn
    oend; dsimp only; rw [hr, hb, hn, ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div, inv]
  · rw [show n.val = 0 by scalar_tac] at inv; simpa using inv

end FV.Ext
