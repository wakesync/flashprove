-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
QuickProof/NetsNoise.lean: the laws of Quick/NetsNoise.
-/
import Quick.NetsNoise
import Plain.Quick.QLib_c
import Plain.K.CReal
import FaceProof.WorkEnd
import FaceProof.SimulatorUncached_0
import Face.SimulatorFacts

namespace Quick.Nets
open HashCore

theorem bitlength_log2 (k : ℕ) : Md.bitlength k = (k + k + 1).log2 := by
  unfold Md.bitlength
  split
  · next h => subst h; rfl
  · next h =>
    rw [Nat.log2_def (k + k + 1), if_pos (by omega), show (k + k + 1) / 2 = k by omega]

theorem bitlength_le {k : ℕ} (h : k < 2 ^ 30) : Md.bitlength k ≤ 30 := by
  unfold Md.bitlength
  split
  · omega
  · next h0 => exact (Nat.log2_lt h0).2 h

theorem slot_tail (s k : UInt64) (hs : s.toNat ≤ 1) (hk : k.toNat < 2 ^ 30) :
    (s * 32768 + (k + k + 1).log2 * 1024 + ((k * 2048) >>> (k + k + 1).log2 &&& 1023)).toNat =
      2 ^ 15 * s.toNat + 2 ^ 10 * Md.bitlength k.toNat + 2 ^ 11 * k.toNat / 2 ^ Md.bitlength k.toNat % 2 ^ 10 := by
  have hb := bitlength_le hk
  have h1 : (k + k + 1).toNat = k.toNat + k.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; omega
  have he : (k + k + 1).log2.toNat = Md.bitlength k.toNat := by
    rw [bitlength_log2, ← h1]; rfl
  generalize (k + k + 1).log2 = e at *
  have h2 : (k * 2048).toNat = 2 ^ 11 * k.toNat := by
    rw [UInt64.toNat_mul, show (2048 : UInt64).toNat = 2048 from rfl]; omega
  have h3 : ((k * 2048) >>> e &&& 1023).toNat = 2 ^ 11 * k.toNat / 2 ^ Md.bitlength k.toNat % 2 ^ 10 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, h2, he, Nat.mod_eq_of_lt (show Md.bitlength k.toNat < 64 by omega),
      Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 10
  rw [UInt64.toNat_add, UInt64.toNat_add, h3, UInt64.toNat_mul, UInt64.toNat_mul, he,
    show (32768 : UInt64).toNat = 32768 from rfl, show (1024 : UInt64).toNat = 1024 from rfl]
  generalize 2 ^ 11 * k.toNat / 2 ^ Md.bitlength k.toNat = q
  omega

theorem slotU_n (W : UInt64) (h : W.toNat < 2 ^ 32) :
    (slotU W).toNat = Md.noiseSlot W.toNat := by
  unfold slotU Md.noiseSlot
  have hx : (if W < 0x80000000 then W else 0xFFFFFFFF - W).toNat = (if W.toNat < 2 ^ 31 then W.toNat else 2 ^ 32 - 1 - W.toNat) := by
    have e : W < 0x80000000 ↔ W.toNat < 2 ^ 31 := UInt64.lt_iff_toNat_lt
    by_cases c : W.toNat < 2 ^ 31
    · rw [if_pos c, if_pos (e.2 c)]
    · rw [if_neg c, if_neg (fun d => c (e.1 d)), UInt64.toNat_sub, show (0xFFFFFFFF : UInt64).toNat = 0xFFFFFFFF from rfl]
      omega
  have hx' : (if W.toNat < 2 ^ 31 then W.toNat else 2 ^ 32 - 1 - W.toNat) < 2 ^ 31 := by split <;> omega
  dsimp only
  rw [← hx] at hx' ⊢
  generalize (if W < 0x80000000 then W else 0xFFFFFFFF - W) = x at *
  have hs : (x >>> 30).toNat = x.toNat / 2 ^ 30 := by
    rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 30
  by_cases c : 2 ^ 30 ≤ x.toNat
  · have h0 : ¬ x >>> 30 = 0 := fun e => by
      rw [e, show (0 : UInt64).toNat = 0 from rfl] at hs; omega
    have hk : (0x7FFFFFFF - x).toNat = 2 ^ 31 - 1 - x.toNat := by
      rw [UInt64.toNat_sub, show (0x7FFFFFFF : UInt64).toNat = 0x7FFFFFFF from rfl]; omega
    rw [if_neg h0, if_pos c, if_pos rfl, slot_tail _ _ (by omega) (by omega), hk, show (x >>> 30).toNat = 1 by omega]
  · have h0 : x >>> 30 = 0 := UInt64.toNat_inj.1 (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega)
    rw [if_pos h0, if_neg c, if_neg (by decide), slot_tail _ _ (by omega) (by omega), show (x >>> 30).toNat = 0 by omega]

end Quick.Nets
