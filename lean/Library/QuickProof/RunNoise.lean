-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
QuickProof/RunNoise.lean: the law of Quick/RunNoise.
-/
import Quick.RunNoise
import Plain.K.CReal
import FaceProof.WorkEnd
import FaceProof.SimulatorUncached_0
import Face.SimulatorFacts
namespace Quick.Run
open HashCore Quick.Nets

theorem len_nib (k s : UInt64) (hs : s = 22 ∨ s = 26) (h1 : 2 ^ s.toNat ≤ k.toNat) (h2 : k.toNat < 16 * 2 ^ s.toNat) :
    s + (((0x4444444433332210 : UInt64) >>> ((k >>> s) * 4)) &&& 15) = (k + k + 1).log2 := by
  have e : (k + k + 1).log2.toNat = (k + k + 1).toNat.log2 := rfl
  have t : k >>> s = (k.toNat / 2 ^ s.toNat).toUInt64 := by
    rcases hs with rfl | rfl <;> simp [← UInt64.toNat_inj, Nat.shiftRight_eq_div_pow] at * <;> omega
  rw [← UInt64.toNat_inj, e, t, eq_comm, Nat.log2_eq_iff (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)]
  generalize hq : k.toNat / 2 ^ s.toNat = q
  rcases hs with rfl | rfl <;> simp only [UInt64.toNat_add k, UInt64.toNat_add (k + k), UInt64.reduceToNat] at * <;>
    have : 1 ≤ q ∧ q < 16 := by omega
  all_goals obtain ⟨q1, q2⟩ := this; interval_cases q <;> simp <;> omega

theorem lenQ_eq (k : UInt64) : lenQ k = (k + k + 1).log2 := by
  unfold lenQ
  split
  · rename_i c
    have := k.toNat_lt
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat] at c ⊢
    split <;> exact len_nib _ _ (by decide) (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)
  · rfl

end Quick.Run
