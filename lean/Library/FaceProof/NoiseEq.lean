-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/NoiseEq.lean: Face/Noise is the table of noise read at the slot of the word, times the temperature that the number names.
Under a key the 32-bit number is the hashed one. The proof takes the number of bits of the distance to the nearer end case by case.
-/
import FaceProof.NoiseTempered
import HashCore.Md.Noise
import HashCore.Oracle
import HashCoreProof.FS.Bits
import HashCoreProof.Hash.Blake2b64Spec

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace FlashProve
open HashCore
theorem keyIn_eq : keyIn = Tag.key := rfl

theorem hashedBlock_eq (key position block : Nat) : hashedBlock key position block = blake2b64 (Md.keyInput key position block) :=
  (Blake2b64Spec.blake2b64_eq_spec _).symm

/-- **The Face's hashed number, by the plain definition of BLAKE2b, is the number W.** -/
theorem hashedNumber_hw (key position word : Nat) : hashedNumber key position word = Md.hw key position word := by
  rw [hashedNumber, hashedNumberBy, hashedBlock_eq, Md.hw, wide32]

theorem noiseNumber_keyed {n : Nat} (k : IsKey n) (position word : Nat) : noiseNumber n position word = Md.hw (Tag.key n) position word := by
  rw [k.noiseNumber, hashedNumber_hw, keyIn_eq]

theorem roundTo24Bits_eq (y : Nat) : roundTo24Bits y = Md.r24 y := by
  have e : bitLength y = Md.bitlength y := rfl
  simp only [roundTo24Bits, Md.r24, e]
  by_cases k : Md.bitlength y - 24 = 0
  · simp [k, Nat.mod_one]
  · simp only [k, if_false, eq_comm (a := 2 ^ (Md.bitlength y - 24))]

theorem logarithmBits_eq : ∀ (n w f : Nat), logarithmBits n w f = Md.blogBits n w f
  | 0, _, _ => rfl
  | n + 1, _, _ => logarithmBits_eq n _ _

theorem logarithmBelow_eq (k y : Nat) : logarithmBelow k y = Md.ln2 (k * 2 ^ 48 - Md.blog y) := by
  have e : bitLength y = Md.bitlength y := rfl
  simp only [logarithmBelow, Md.ln2, Md.blog, logarithmBits_eq, e]

theorem gumbel_eq (x : Nat) : gumbel x = Md.gu x := by
  simp only [gumbel, Md.gu, roundTo24Bits_eq, logarithmBelow_eq]

theorem bitLength_spec (k : Nat) : k < 2 ^ bitLength k ∧ (bitLength k ≠ 0 → 2 ^ (bitLength k - 1) ≤ k) := by
  unfold bitLength
  split
  · next h => simp [h]
  · next h => exact ⟨Nat.lt_log2_self, fun _ => Nat.log2_self_le h⟩

/-- The range of a slot is the set of numbers with the same eleven leading bits. -/
theorem kRange_eq {k e : Nat} (he : e ≤ 30) (h1 : k < 2 ^ e) (h2 : e ≠ 0 → 2 ^ (e - 1) ≤ k) :
    Md.kRange e (2 ^ 11 * k / 2 ^ e % 2 ^ 10) =
      some (k / 2 ^ (e - 11) * 2 ^ (e - 11), k / 2 ^ (e - 11) * 2 ^ (e - 11) + 2 ^ (e - 11) - 1) := by
  unfold Md.kRange
  interval_cases e <;> simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true, if_false, ne_eq,
    not_false_eq_true, forall_const, Nat.le_refl] at h1 h2 ⊢
  all_goals first
    | (rw [if_pos (by omega)]; simp only [Option.some.injEq, Prod.mk.injEq]; omega)
    | (simp only [Option.some.injEq, Prod.mk.injEq]; omega)

/-- The plain noise is the table of noise at the slot of the 32-bit number, whatever makes the number. -/
theorem plainNoise_slot (bits seed position word : Nat) :
    plainNoise bits seed position word = Md.TNc bits (Md.noiseSlot (noiseNumber seed position word)) := by
  simp only [plainNoise, Md.TNc_eq, Md.TN, gumbel_eq]
  generalize noiseNumber seed position word = w
  simp only [Md.noiseSlot]
  have hx : (if w < 2 ^ 31 then w else 2 ^ 32 - 1 - w) < 2 ^ 31 := by split <;> omega
  generalize (if w < 2 ^ 31 then w else 2 ^ 32 - 1 - w) = x at hx
  congr 1
  have eb : ∀ y, Md.bitlength y = bitLength y := fun _ => rfl
  have key : ∀ (side k : Nat), side ≤ 1 → k < 2 ^ 30 →
      Md.TG (2 ^ 15 * side + 2 ^ 10 * bitLength k + 2 ^ 11 * k / 2 ^ bitLength k % 2 ^ 10) =
        let u := 2 ^ (bitLength k - 11)
        if side = 0 then (Md.gu (k / u * u) + Md.gu (k / u * u + u - 1)) / 2
        else (Md.gu (2 ^ 31 - 1 - (k / u * u + u - 1)) + Md.gu (2 ^ 31 - 1 - k / u * u)) / 2 := by
    intro side k hs hk
    obtain ⟨h1, h2⟩ := bitLength_spec k
    generalize bitLength k = e at h1 h2
    have he : e ≤ 30 := by
      by_contra h
      have := h2 (by omega)
      have : 2 ^ 30 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hr := kRange_eq he h1 h2
    have hm : 2 ^ 11 * k / 2 ^ e % 2 ^ 10 < 2 ^ 10 := Nat.mod_lt _ (by omega)
    generalize 2 ^ 11 * k / 2 ^ e % 2 ^ 10 = m at hr hm
    have e1 : (2 ^ 15 * side + 2 ^ 10 * e + m) / 2 ^ 10 % 2 ^ 5 = e := by omega
    have e2 : (2 ^ 15 * side + 2 ^ 10 * e + m) % 2 ^ 10 = m := by omega
    have e3 : (2 ^ 15 * side + 2 ^ 10 * e + m) / 2 ^ 15 = side := by omega
    unfold Md.TG Md.xRange
    rw [if_pos (by omega), e1, e2, e3, hr]
    by_cases h0 : side = 0 <;> simp only [h0, Option.map_some, if_true, if_false]
  by_cases h : x < 2 ^ 30
  · have := key 0 x (by omega) h
    simp only [h, Nat.not_le.2 h, if_true, if_false, eb, Nat.zero_ne_one] at this ⊢
    exact this.symm
  · have := key 1 (2 ^ 31 - 1 - x) (by omega) (by omega)
    simp only [h, Nat.not_lt.1 h, if_true, if_false, eb, Nat.one_ne_zero] at this ⊢
    rw [this, Nat.add_comm]

theorem plainNoise_keyed {n : Nat} (k : IsKey n) (bits position word : Nat) :
    plainNoise bits n position word = Md.TNc bits (Md.noiseSlot (Md.hw (Tag.key n) position word)) := by
  rw [plainNoise_slot, noiseNumber_keyed k]

end FlashProve
