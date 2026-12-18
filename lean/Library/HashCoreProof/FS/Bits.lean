-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/Bits.lean: bytes, bits and digests are read back as written.
-/
import Mathlib.Tactic
import HashCore.Bridge
namespace HashCore
open VerifiableInference

theorem digestOfDig_digOfDigest (d : Digest) : digestOfDig (digOfDigest d) = d := by
  funext i
  rw [digestOfDig, digOfDigest, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dif_pos i.2]; rfl

theorem digOfDigest_digestOfDig (d : Dig) : digOfDigest (digestOfDig d) = d := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [digOfDigest, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dif_pos hi]; rfl

/-- Digests of the model and 256-bit numbers. -/
def digEquiv : Digest ≃ Dig := ⟨digOfDigest, digestOfDig, digestOfDig_digOfDigest, digOfDigest_digestOfDig⟩

theorem digOfDigest_injective : Function.Injective digOfDigest := digEquiv.injective
theorem digestOfDig_injective : Function.Injective digestOfDig := digEquiv.symm.injective

theorem byteOfBits_bits (x : UInt8) (l : BitString) :
    byteOfBits ((List.range 8).map x.toNat.testBit ++ l) = x := by
  have : ∀ n < 256, (((List.range 8).map n.testBit).foldr (fun (b : Bool) acc => b.toNat + 2 * acc) 0) = n := by
    decide +kernel
  rw [byteOfBits, List.take_left' (by simp), this _ x.toNat_lt]; simp

theorem length_bitsOfBytes (b : Bytes) : (bitsOfBytes b).length = 8 * b.length := by
  induction b with
  | nil => rfl
  | cons x b ih => simp only [bitsOfBytes, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; omega

theorem bytesOfBits_bitsOfBytes (b : Bytes) : bytesOfBits (bitsOfBytes b) = b := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    have e : bitsOfBytes (x :: b) = (List.range 8).map x.toNat.testBit ++ bitsOfBytes b := rfl
    rw [bytesOfBits, length_bitsOfBytes, Nat.mul_div_cancel_left _ (by omega)] at ih ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · rw [e]; exact byteOfBits_bits x _
    · refine Eq.trans ?_ ih
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp]
      rw [e, show 8 * (i + 1) = 8 + 8 * i by omega, ← List.drop_drop, List.drop_left' (by simp)]

theorem bitsOfBytes_injective : Function.Injective bitsOfBytes :=
  Function.LeftInverse.injective bytesOfBits_bitsOfBytes

theorem length_le (k n : ℕ) : (le k n).length = k := by simp [le]

theorem ofLE_le (k n : ℕ) : ofLE (le k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [le, ofLE, Nat.mod_one]
  | succ k ih =>
    have : le (k + 1) n = n.toUInt8 :: le k (n / 256) := by
      simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, mul_add, pow_add, mul_comm 256]
    rw [this, ofLE, List.foldr_cons, ← ofLE, ih, pow_succ', Nat.mod_mul]
    simp

theorem le_inj {k m n : ℕ} (hm : m < 256 ^ k) (hn : n < 256 ^ k) (h : le k m = le k n) : m = n := by
  have := congrArg ofLE h
  rwa [ofLE_le, ofLE_le, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at this

theorem Dig.length_bytes (d : Dig) : d.bytes.length = 32 := length_le _ _

theorem Dig.ofBytes_bytes (d : Dig) : Dig.ofBytes d.bytes = d := by
  rw [Dig.ofBytes, Dig.bytes, ofLE_le, Nat.mod_eq_of_lt (by simpa using d.isLt)]; simp

end HashCore
