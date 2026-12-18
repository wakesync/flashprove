-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import HashCore.Hash64
import HashCoreProof.Hash.Blake2bSpec

/-!
HashCoreProof/Hash/Blake2b64Spec.lean: HashCore.blake2b64 (HashCore/Hash64.lean, the hashed noise) is the plain definition's BLAKE2b with no key and a
64-byte digest: Spec.blake2b of ThirdParty/BLAKE2/Blake2bRef.lean (FlashProve 0.16.0's Run/Blake2b/Spec.lean). blake2b64_eq_spec says so of the number.
The twin of HashCoreProof/Hash/Blake2bSpec.lean; the work is spec_eq_state of
HashCoreProof/Hash/Blake2b/SpecThm.lean, whose folder is FlashProve 0.16.0's. Nothing here says that the hash looks random, or that its output at 64 bytes
is independent of its output at 32.
-/

set_option autoImplicit false
namespace HashCore.Blake2b64Spec
open _root_.Run.Blake2b
open HashCore.Blake2bSpec (u64_le ofLE_cons ofLE_lt le_succ le_ofLE)

/-- The 64 bytes of a chaining value are those of its eight words. -/
theorem bytes64 (s : ChainingValue) : (s.bytes64.data.extract 0 64).toList =
    (long8 s.h0).toList ++ (long8 s.h1).toList ++ (long8 s.h2).toList ++ (long8 s.h3).toList ++
      (long8 s.h4).toList ++ (long8 s.h5).toList ++ (long8 s.h6).toList ++ (long8 s.h7).toList := by
  unfold ChainingValue.bytes64
  have e : (ByteArray.emptyWithCapacity 64).data.toList = [] := rfl
  simp only [data_store64, Array.toList_extract, Array.toList_append, e, long8, List.extract_eq_take_drop, List.cons_append,
    List.nil_append, List.drop_zero, Nat.sub_zero, List.take_succ_cons, List.take_nil]

/-- Eight words by shifts are eight digits to the base 2^64. -/
theorem shifts (a b c d e f g h : Nat) :
    a + (b <<< 64) + (c <<< 128) + (d <<< 192) + (e <<< 256) + (f <<< 320) + (g <<< 384) + (h <<< 448) =
      a + 2 ^ 64 * (b + 2 ^ 64 * (c + 2 ^ 64 * (d + 2 ^ 64 * (e + 2 ^ 64 * (f + 2 ^ 64 * (g + 2 ^ 64 * (h + 2 ^ 64 * 0))))))) := by
  have p : ∀ (x n : Nat), x <<< (64 + n) = 2 ^ 64 * (x <<< n) := fun x n => by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_left_comm]
  have q : ∀ x : Nat, x <<< 64 = 2 ^ 64 * x := fun x => by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [show (448 : Nat) = 64 + (64 + (64 + (64 + (64 + (64 + 64))))) from rfl, show (384 : Nat) = 64 + (64 + (64 + (64 + (64 + 64)))) from rfl,
    show (320 : Nat) = 64 + (64 + (64 + (64 + 64))) from rfl, show (256 : Nat) = 64 + (64 + (64 + 64)) from rfl,
    show (192 : Nat) = 64 + (64 + 64) from rfl, show (128 : Nat) = 64 + 64 from rfl]
  simp only [p, q]
  generalize 2 ^ 64 = K
  simp only [Nat.mul_add, Nat.mul_zero, Nat.add_zero, Nat.add_assoc]

theorem ofLE_long8 (x : UInt64) (r : Bytes) : ofLE ((long8 x).toList ++ r) = x.toNat + 2 ^ 64 * ofLE r := u64_le x (ofLE r)

/-- These bytes, read little-endian, are the number of the eight words. -/
theorem out64_eq (s : ChainingValue) : ofLE (s.bytes64.data.extract 0 64).toList = wideNat s := by
  have z : ofLE (long8 s.h7).toList = s.h7.toNat + 2 ^ 64 * 0 := u64_le s.h7 0
  refine Eq.trans ?_ (shifts _ _ _ _ _ _ _ _).symm
  rw [bytes64]
  simp only [List.append_assoc, ofLE_long8, z]

/-- blake2bWide is the last chaining value of the one-call form without a key at the output length 64. -/
theorem wide_eq_state (l : Bytes) : blake2bWide l = (state ⟨#[]⟩ ⟨l.toArray⟩ 64).h := by
  have e : (⟨l.toArray⟩ : ByteArray) = l.toByteArray := by
    apply ByteArray.ext
    simp
  rw [e]
  unfold blake2bWide state
  simp only [Blake.blockPlain_eq]
  rfl

/-- **blake2b64 is the plain definition's BLAKE2b**, with a 64-byte digest and no key, the digest read little-endian, for every message. -/
theorem blake2b64_eq_spec (l : Bytes) : blake2b64 l = ofLE (Spec.blake2b #[] l.toArray 64).toList := by
  rw [spec_eq_state #[] l.toArray 64 (by decide) (by decide) (by decide), out64_eq, blake2b64, wide_eq_state]

end HashCore.Blake2b64Spec
