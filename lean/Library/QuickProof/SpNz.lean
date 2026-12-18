-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
QuickProof/SpNz.lean: the law of Quick/SpNz.
-/
import Quick.SpNz
import QuickProof.ChAidNz
namespace Quick.Nz
open HashCore Quick.Nets Quick.Run Finset

theorem neg_bit (x : UInt32) : (0 : UInt32) - x >>> 31 = if x.toNat < 2 ^ 31 then 0 else 0xFFFFFFFF := by
  have := x.toNat_lt
  rw [← UInt32.toNat_inj]
  split <;> simp only [UInt32.toNat_shiftRight, UInt32.toNat_sub, UInt32.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod] <;> omega

theorem lt_mask (k c : UInt32) (hk : k.toNat < 2 ^ 31) (hc : c.toNat < 2 ^ 31) :
    below k c = if k.toNat < c.toNat then 0xFFFFFFFF else 0 := by
  have e : ∀ x : UInt32, x.toNat < 2 ^ 31 → x.toInt32.toInt = x.toNat := fun x h => by
    rw [← Int32.toInt_toBitVec, UInt32.toBitVec_toInt32, BitVec.toInt_eq_toNat_of_lt (by simpa using (by omega : 2 * x.toNat < 2 ^ 32))]; rfl
  have : k.toInt32 < c.toInt32 ↔ k.toNat < c.toNat := by rw [Int32.lt_iff_toInt_lt, e k hk, e c hc]; omega
  rw [below, decide_eq_decide.2 this]
  split <;> rename_i g
  · rw [decide_eq_true g]; rfl
  · rw [decide_eq_false g]; rfl

theorem or_add (g h : UInt32) (hg : g.toNat < 2 ^ 15) (hh : h.toNat % 2 ^ 15 = 0) : (g ||| h).toNat = g.toNat + h.toNat := by
  rw [UInt32.toNat_or, ← Nat.div_add_mod h.toNat (2 ^ 15), hh, Nat.add_zero, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hg, Nat.add_comm]

theorem idx32_eq (W : UInt64) (hW : W.toNat < 2 ^ 32) : (idx32 W.toUInt32).toUInt64 = idx W := by
  have e1 := flip_n W 31 31 0xFFFFFFFF rfl rfl (by decide) hW
  have hV : W.toUInt32.toNat = W.toNat := by rw [UInt64.toNat_toUInt32]; omega
  unfold idx idx32
  dsimp only
  generalize W.toUInt32 = V at hV
  have e3 : (V ^^^ ((0 : UInt32) - (V <<< 1) >>> 31)).toNat = if V.toNat % 2 ^ 31 < 2 ^ 30 then V.toNat else 2 ^ 32 - 1 - V.toNat := by
    have s : (V <<< 1).toNat = V.toNat * 2 % 2 ^ 32 := by simp [Nat.shiftLeft_eq]
    rw [neg_bit, s]
    split <;> rename_i g
    · rw [if_pos (by omega), UInt32.xor_zero]
    · rw [if_neg (by omega), UInt32.toNat_xor]; exact xor_ones (n := 32) V.toNat_lt
  generalize V ^^^ _ = u at e3 ⊢
  generalize W ^^^ _ = x at e1 ⊢
  have hx : x.toNat < 2 ^ 31 := by rw [e1]; split <;> omega
  have e2 := flip_n x 30 30 0x7FFFFFFF rfl rfl (by decide) hx
  generalize x ^^^ _ = k at e2 ⊢
  have hk : k.toNat < 2 ^ 30 := by rw [e2]; split <;> omega
  have es : (x >>> 30).toNat = x.toNat / 2 ^ 30 := by
    simp only [UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.shiftRight_eq_div_pow]
  generalize x >>> 30 = s at es
  have e4 : (u &&& 0x3FFFFFFF).toNat = k.toNat := by
    rw [UInt32.toNat_and, show (0x3FFFFFFF : UInt32).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e3, e2, e1]
    repeat' split
    all_goals omega
  have e5 : (u >>> (14 : UInt32) &&& (0x20000 : UInt32)).toNat = s.toNat * 131072 := by
    have b : u.toNat / 2 ^ 31 = s.toNat := by
      rw [e3, es, e1]
      repeat' split
      all_goals omega
    have := u.toNat_lt
    rw [UInt32.toNat_and, show (0x20000 : UInt32).toNat = 2 ^ 17 from rfl, Nat.and_two_pow, UInt32.toNat_shiftRight,
      show (14 : UInt32).toNat % 32 = 14 from rfl, Nat.testBit_shiftRight, Nat.testBit_eq_decide_div_mod_eq]
    by_cases g : s.toNat = 0
    · rw [decide_eq_false (by omega), g]; rfl
    · rw [decide_eq_true (by omega), show s.toNat = 1 by omega]; rfl
  have hs : s.toNat < 2 := by omega
  generalize u &&& 0x3FFFFFFF = j at e4 ⊢
  generalize (u >>> (14 : UInt32) &&& (0x20000 : UInt32)) = b at e5 ⊢
  have m : ∀ y : UInt64, (y &&& 0x3FFFF).toNat = y.toNat % 2 ^ 18 := fun y => by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 18
  clear e1 e2 e3 es
  have a1 : (4294967295 : UInt32) &&& 10 = 10 := rfl
  have a2 : (4294967295 : UInt32) &&& 5 = 5 := rfl
  have a3 : (4294967295 : UInt32) &&& 65536 = 65536 := rfl
  have a4 : (4294967295 : UInt32) &&& 32768 = 32768 := rfl
  rw [← UInt64.toNat_inj, UInt32.toNat_toUInt64, m, lt_bit k _ (by omega) (by decide), lt_mask j _ (by omega) (by decide), e4]
  by_cases c : k.toNat < 0x100000
  · rw [if_pos (by simpa using c), if_pos (by simpa using c)]
    simp only [a1, a3, UInt64.reduceMul]
    have s1 : (j <<< (10 : UInt32)).toNat = k.toNat * 1024 := by simp [Nat.shiftLeft_eq, e4]; omega
    have s2 : (k <<< (10 : UInt64)).toNat = k.toNat * 1024 := by simp [Nat.shiftLeft_eq]; omega
    generalize j <<< (10 : UInt32) = j1 at s1
    generalize k <<< (10 : UInt64) = k1 at s2
    rw [lt_bit _ _ (by omega) (by decide), lt_mask _ _ (by omega) (by decide), s1, s2]
    by_cases d : k.toNat * 1024 < 0x2000000
    · rw [if_pos (by simpa using d), if_pos (by simpa using d), or_add]
      all_goals simp [a2, a4, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, s1, s2, e5]
      all_goals omega
    · rw [if_neg (by simpa using d), if_neg (by simpa using d), or_add]
      all_goals simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, s1, s2, e5]
      all_goals omega
  · rw [if_neg (by simpa using c), if_neg (by simpa using c)]
    simp only [UInt32.zero_and, UInt64.reduceMul, UInt32.shiftLeft_zero, UInt64.shiftLeft_zero]
    rw [lt_bit _ _ (by omega) (by decide), lt_mask _ _ (by omega) (by decide), e4]
    by_cases d : k.toNat < 0x2000000
    · rw [if_pos (by simpa using d), if_pos (by simpa using d), or_add]
      all_goals simp [a2, a4, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, e4, e5]
      all_goals omega
    · rw [if_neg (by simpa using d), if_neg (by simpa using d), or_add]
      all_goals simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, e4, e5]
      all_goals omega

theorem lo_of {x : UInt64} (h : x.toNat < 2 ^ 32) : lo x = x := by
  rw [← UInt64.toNat_inj, lo, lo32_n]; omega
theorem lo_lt (x : UInt64) : (lo x).toNat < 2 ^ 32 := by rw [lo, lo32_n]; omega

def Ix.ws (v : Ix) : Ws := ⟨v.w0.toUInt64, v.w1.toUInt64, v.w2.toUInt64, v.w3.toUInt64, v.w4.toUInt64, v.w5.toUInt64, v.w6.toUInt64, v.w7.toUInt64, v.w8.toUInt64, v.w9.toUInt64, v.w10.toUInt64, v.w11.toUInt64, v.w12.toUInt64, v.w13.toUInt64, v.w14.toUInt64, v.w15.toUInt64, 0⟩

theorem rd_eq (t : Tb) (i : UInt32) (h : i.toNat < 262144) : t.rd i h = t.at i.toUInt64 := by
  have : (i.toUInt64 &&& 0x3FFFF).toUSize = i.toUSize := by
    have m : i.toUInt64 &&& 0x3FFFF = i.toUInt64 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt32.toNat_toUInt64]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 18).trans (Nat.mod_eq_of_lt h)
    rw [m, UInt32.toUSize_toUInt64]
  simp only [Tb.rd, Tb.at, this]

theorem mac2_ac (s : Sm) (t : Tb) (v : Ix) (b : Blk) : (mac2 s t v (blOf b)).ac = mac s.ac t v.ws b := by
  simp only [mac2, mac, Sm.ac, blOf, Ix.ws, rd_eq]

end Quick.Nz
