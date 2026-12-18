-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import HashCore.Hash
import HashCoreProof.Hash.Blake2b.SpecThm

/-!
HashCoreProof/Hash/Blake2bSpec.lean: HashCore.blake2b is the plain definition's BLAKE2b. blake2b_eq_spec: for every message l,
HashCore.blake2b l is the digest of Spec.blake2b (ThirdParty/BLAKE2/Blake2bRef.lean, FlashProve 0.16.0's
Run/Blake2b/Spec.lean) with no key and a 64-byte digest, at spreadBytes of the message, its first 32 bytes read little-endian (Dig.ofBytes).
spec_eq_bytes says the same of the 32 bytes.

The work is spec_eq_state of HashCoreProof/Hash/Blake2b/SpecThm.lean; the files of that folder are FlashProve 0.16.0's.
This file adds the passage from the digest's bytes to a number.
-/

namespace HashCore.Blake2bSpec
open _root_.Run.Blake2b

/-- The eight little-endian bytes of a word, read back. -/
theorem u64_le (x : UInt64) (acc : Nat) :
    (x.toUInt8).toNat + 256 * (((x >>> 8).toUInt8).toNat + 256 * (((x >>> 16).toUInt8).toNat +
      256 * (((x >>> 24).toUInt8).toNat + 256 * (((x >>> 32).toUInt8).toNat + 256 * (((x >>> 40).toUInt8).toNat +
      256 * (((x >>> 48).toUInt8).toNat + 256 * (((x >>> 56).toUInt8).toNat + 256 * acc))))))) =
      x.toNat + 2 ^ 64 * acc := by
  have hx := x.toNat_lt
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  simp only [UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
  omega

/-- The first 32 bytes of a chaining value are those of its first four words. -/
theorem bytes32 (s : ChainingValue) : (s.bytes64.data.extract 0 32).toList =
    (long8 s.h0).toList ++ (long8 s.h1).toList ++ (long8 s.h2).toList ++ (long8 s.h3).toList := by
  unfold ChainingValue.bytes64
  have e : (ByteArray.emptyWithCapacity 64).data.toList = [] := rfl
  simp only [data_store64, Array.toList_extract, Array.toList_append, e, long8, List.extract_eq_drop_take, List.cons_append,
    List.nil_append, List.drop_zero, Nat.sub_zero, List.take_succ_cons, List.take_zero]

/-- These bytes, read little-endian, are the number of the four words. -/
theorem out_eq (s : ChainingValue) : Dig.ofBytes (s.bytes64.data.extract 0 32).toList =
    BitVec.ofNat 256 (s.h0.toNat + (s.h1.toNat <<< 64) + (s.h2.toNat <<< 128) + (s.h3.toNat <<< 192)) := by
  rw [bytes32]
  simp only [long8, List.cons_append, List.nil_append, Dig.ofBytes, ofLE, List.foldr_cons, List.foldr_nil]
  rw [u64_le s.h3 0, u64_le s.h2, u64_le s.h1, u64_le s.h0]
  apply congrArg (BitVec.ofNat 256)
  simp only [Nat.shiftLeft_eq]
  omega

/-- The first 32 bytes of the plain definition's 64-byte digest. -/
theorem spec_take (l : Bytes) : (Spec.blake2b #[] l.toArray 64).toList.take 32 =
    ((state ⟨#[]⟩ ⟨l.toArray⟩ 64).h.bytes64.data.extract 0 32).toList := by
  rw [spec_eq_state #[] l.toArray 64 (by decide) (by decide) (by decide)]
  simp only [Array.toList_extract, List.extract_eq_drop_take, List.drop_zero, Nat.sub_zero, List.take_take]
  rfl

/-- **Our BLAKE2b is the plain definition's**, with a 64-byte digest and no key, at spreadBytes of the message, the first 32 bytes read little-endian
(Dig.ofBytes), for every message. -/
theorem blake2b_eq_spec (l : Bytes) :
    HashCore.blake2b l = Dig.ofBytes ((Spec.blake2b #[] (spreadBytes l).toArray 64).toList.take 32) := by
  have e : (⟨(spreadBytes l).toArray⟩ : ByteArray) = (spreadBytes l).toByteArray := by
    apply ByteArray.ext
    simp
  rw [spec_take, out_eq, e]
  unfold HashCore.blake2b state
  simp only [Blake.blockPlain_eq]
  rfl

theorem ofLE_cons (a : UInt8) (r : Bytes) : ofLE (a :: r) = a.toNat + 256 * ofLE r := rfl

theorem ofLE_lt : ∀ b : Bytes, ofLE b < 256 ^ b.length
  | [] => by decide
  | a :: r => by
    have := ofLE_lt r
    have h := a.toNat_lt
    rw [ofLE_cons, List.length_cons, Nat.pow_succ]
    omega

theorem le_succ (k n : Nat) : le (k + 1) n = n.toUInt8 :: le k (n / 256) := by
  unfold le
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg (List.cons _) (List.map_congr_left fun i _ => ?_)
  show (n >>> (8 * (i + 1))).toUInt8 = _
  rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow n 8]

theorem le_ofLE : ∀ b : Bytes, le b.length (ofLE b) = b
  | [] => rfl
  | a :: r => by
    have ha := a.toNat_lt
    have h1 : (a.toNat + 256 * ofLE r).toUInt8 = a := by
      apply UInt8.toNat_inj.1
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    have h2 : (a.toNat + 256 * ofLE r) / 256 = ofLE r := by omega
    rw [List.length_cons, le_succ, ofLE_cons, h1, h2, le_ofLE r]

/-- The same on bytes: the first 32 bytes of the plain definition's digest are ours. -/
theorem spec_eq_bytes (l : Bytes) : (Spec.blake2b #[] (spreadBytes l).toArray 64).toList.take 32 = (HashCore.blake2b l).bytes := by
  have hlen : ((Spec.blake2b #[] (spreadBytes l).toArray 64).toList.take 32).length = 32 := by
    rw [spec_take, bytes32]
    simp only [long8, List.length_append, List.length_cons, List.length_nil]
  rw [blake2b_eq_spec]
  generalize (Spec.blake2b #[] (spreadBytes l).toArray 64).toList.take 32 = b at hlen
  have hlt := ofLE_lt b
  have e := le_ofLE b
  rw [hlen] at hlt e
  unfold Dig.bytes Dig.ofBytes
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e]

end HashCore.Blake2bSpec
