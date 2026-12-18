-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL's hash function on lists of bytes. Nothing here speaks of Rust. Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part. -/
import KL.Hash
import FaceProof.WorkEnd
import FV.Proof.BlakeMath
open FlashProve.Compiler (littleEndian number tagged lastNumber endRule)
open Quick.Run (L)
open FV.Blake
namespace FV.Hash

/-- KL.Hash.blake true, on lists. -/
def H (x : List UInt8) : List UInt8 := KL.File.hashL (KL.Hash.blake true) x
/-- KL.Hash.blake false, on lists. -/
def plain (x : List UInt8) : List UInt8 := KL.File.hashL (KL.Hash.blake false) x
/-- String i of a toss. -/
def string (seed : List UInt8) (i : ℕ) : List UInt8 := plain (seed ++ littleEndian 8 i ++ [8])
def strings (seed : List UInt8) (lo n : ℕ) : List UInt8 := (List.range' lo n).flatMap (string seed)

theorem L_blake (x : ByteArray) : L (KL.Hash.blake true x) = H (L x) := by rw [H, KL.File.hashL, Quick.Run.toByteArray_L]
theorem L_blake_false (x : ByteArray) : L (KL.Hash.blake false x) = plain (L x) := by rw [plain, KL.File.hashL, Quick.Run.toByteArray_L]

theorem H_evaluate (x) : H x = (FlashProve.Compiler.hash x).evaluate (KL.Hash.hashBy true) := KL.File.hashL_eq (KL.Hash.blake_eq true) x
theorem plain_evaluate (x) : plain x = (FlashProve.Compiler.hash x).evaluate (KL.Hash.hashBy false) := KL.File.hashL_eq (KL.Hash.blake_eq false) x
theorem plain_blake2b (x) : plain x = (HashCore.blake2b x).bytes := by rw [plain_evaluate, KL.Hash.off (by simp)]
theorem plain_eq (x) : plain x = standard (HashCore.spreadBytes x) := by rw [plain_blake2b, blake2b_bytes]

@[simp] theorem H_length (x) : (H x).length = 32 := by rw [H_evaluate, FlashProve.Compiler.evaluate_hash, Quick.Run.bytes_length]
@[simp] theorem plain_length (x) : (plain x).length = 32 := by rw [plain_blake2b, Quick.Run.bytes_length]
@[simp] theorem string_length (seed i) : (string seed i).length = 32 := plain_length _

/-! ## Moved inputs -/

theorem spread_eq (x : List UInt8) :
    HashCore.spreadBytes x = if x.length % 2 = 1 ∧ x.getD (x.length - 1) 0 = 64 then x ++ .replicate 41 0 ++ [64] else x := by
  refine if_congr (and_congr_right fun _ => ?_) (List.append_assoc ..).symm rfl
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  cases x[x.length - 1]? <;> simp

theorem plain_standard {x : List UInt8} (h : ¬ (x.length % 2 = 1 ∧ x.getD (x.length - 1) 0 = 64)) : plain x = standard x := by
  rw [plain_eq, spread_eq, if_neg h]

/-! ## The rule on last numbers -/

theorem H_plain {x : List UInt8} (h : ¬ (x.length = 41 ∧ (x.drop 32).take 9 ∈ KL.Hash.ends)) : H x = plain x := by
  rw [H_evaluate, KL.Hash.off fun c => h c.2, plain_blake2b]

/-- Two bytes that every test of a last number has. -/
theorem H_plain_of_bytes {x : List UInt8} (h : ¬ (x.length = 41 ∧ x.getD 32 0 = 255 ∧ x.getD 40 0 = 44)) : H x = plain x :=
  H_plain fun c => h ⟨c.1, by
    have := (by decide +kernel : ∀ e ∈ KL.Hash.ends, e.getD 0 0 = 255 ∧ e.getD 8 0 = 44) _ c.2
    simp only [getD_take, getD_drop] at this; exact this⟩

/-- The number passes the test of work at this state. -/
def Passes (state : List UInt8) (odds v : ℕ) : Prop := number (plain (state ++ littleEndian 8 v ++ [44])) % odds = 0
/-- It is a last number, and no smaller one passes. -/
def EndsSearch (state : List UInt8) (v : ℕ) : Prop := ∃ b, 1 ≤ b ∧ b ≤ 32 ∧ v = lastNumber b ∧ ∀ c < v, ¬ Passes state (2 ^ b) c

section
open FlashProve.Compiler (testIn NoneBelow evaluate_hash)

theorem testIn_eq (d : HashCore.Dig) (c) : testIn d c = d.bytes ++ littleEndian 8 c ++ [44] :=
  if_pos (by simp [Quick.Run.bytes_length, Quick.Run.le_length])

theorem noneBelow_iff (b n d) : NoneBelow (HashCore.Game.fn FlashProve.blake2b) b n d ↔ ∀ c < n, ¬ Passes d.bytes (2 ^ b) c := by
  refine forall₂_congr fun c _ => ?_
  rw [Passes, ← testIn_eq, plain_evaluate, evaluate_hash, HashCore.Dig.bytes, show HashCore.le = littleEndian from rfl, number_littleEndian,
    show 8 * 32 = 256 from rfl, BitVec.toNat_mod_cancel, KL.Hash.hashBy, if_neg (by simp)]
  rfl

theorem H_of_ends {state : List UInt8} (hs : state.length = 32) {v} (h : EndsSearch state v) :
    H (state ++ littleEndian 8 v ++ [44]) = .replicate 32 0 := by
  obtain ⟨d, rfl⟩ : ∃ d : HashCore.Dig, d.bytes = state := ⟨_, Quick.Run.bytes_ofBytes _ hs⟩
  obtain ⟨b, h1, h2, rfl, no⟩ := h
  rw [H_evaluate, ← testIn_eq, FlashProve.Compiler.hash_eq, KL.Hash.hashBy, if_pos rfl]
  simp only [VerifiableInference.DeterministicOracleAlgorithm.evaluate]
  rw [FlashProve.Compiler.on_last _ h1 h2 d ((noneBelow_iff ..).2 no)]
  decide +kernel

theorem H_of_not_ends {state : List UInt8} (hs : state.length = 32) {v} (lt : v < 2 ^ 64) (h : ¬ EndsSearch state v) :
    H (state ++ littleEndian 8 v ++ [44]) = plain (state ++ littleEndian 8 v ++ [44]) := by
  obtain ⟨d, rfl⟩ : ∃ d : HashCore.Dig, d.bytes = state := ⟨_, Quick.Run.bytes_ofBytes _ hs⟩
  have st : FlashProve.Compiler.stateOf (HashCore.bitsOfBytes (testIn d v)) = d.bytes := by
    rw [testIn_eq, List.append_assoc]; exact FlashProve.Compiler.stateOf_bits _ _ hs
  have : endRule.on FlashProve.blake2b (HashCore.bitsOfBytes (testIn d v)) = FlashProve.blake2b (HashCore.bitsOfBytes (testIn d v)) := by
    unfold VerifiableInference.HashRule.on endRule
    rw [st]
    split
    · rfl
    next b e =>
    have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some e)
    have e0 := List.find?_some e
    have e1 : testIn d v = testIn d (lastNumber b) := HashCore.bitsOfBytes_injective (of_decide_eq_true e0)
    have : 2 ^ (b + 9) ≤ 2 ^ 41 := Nat.pow_le_pow_right two_pos (by omega)
    rw [testIn_eq, testIn_eq] at e1
    have e2 := congrArg number (List.append_cancel_left (List.append_cancel_right e1))
    rw [number_littleEndian, number_littleEndian, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (by unfold lastNumber; omega)] at e2
    rw [FlashProve.Compiler.evaluate_bind, if_neg]; rfl
    rw [FlashProve.Compiler.nonePasses_iff]
    exact fun q => h ⟨b, m.1, by omega, e2, (noneBelow_iff ..).1 (by simpa [NoneBelow, e2] using q)⟩
  rw [H_evaluate, plain_evaluate, ← testIn_eq, FlashProve.Compiler.hash_eq, KL.Hash.hashBy, KL.Hash.hashBy, if_pos rfl, if_neg (by simp)]
  simp only [VerifiableInference.DeterministicOracleAlgorithm.evaluate, this]
end

/-- The three parts of a message of 41 bytes. -/
theorem parts41 {x : List UInt8} (h : x.length = 41) : x = x.take 32 ++ littleEndian 8 (number ((x.drop 32).take 8)) ++ [x.getD 40 0] := by
  rw [littleEndian_number (by simp [h]), ← List.take_add]
  conv_lhs => rw [← List.take_append_drop 40 x, Quick.Run.drop_cons_getD x 40 (by omega), List.drop_of_length_le (by omega)]

/-! ## Coins -/

theorem string_standard {seed : List UInt8} (h : seed.length = 32) (i) : string seed i = standard (seed ++ littleEndian 8 i ++ [8]) :=
  plain_standard (by rw [getD_append]; simp [h])

@[simp] theorem strings_length (seed lo n) : (strings seed lo n).length = 32 * n := by simp [strings, Nat.mul_comm]

theorem strings_add (seed lo m n) : strings seed lo (m + n) = strings seed lo m ++ strings seed (lo + m) n := by
  rw [strings, ← List.range'_append_1, List.flatMap_append]; rfl

theorem strings_take (seed lo) {m n k} (hm : k ≤ 32 * m) (hn : k ≤ 32 * n) : (strings seed lo m).take k = (strings seed lo n).take k := by
  have e {m} (n) (h : k ≤ 32 * m) : (strings seed lo (m + n)).take k = (strings seed lo m).take k := by
    rw [strings_add, List.take_append_of_le_length (by simpa)]
  rw [← e n hm, ← e m hn, Nat.add_comm]

theorem strings_get (seed lo) {n i} (h : i < n) : ((strings seed lo n).drop (32 * i)).take 32 = string seed (lo + i) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + (1 + k) := ⟨n - i - 1, by omega⟩
  rw [strings_add, strings_add, List.drop_left' (by simp), List.take_left' (by simp)]; simp [strings]

theorem drawn_num (rule) {state : ByteArray} (h : state.size = 32) {count i : ℕ} (hi : i < count) :
    (KL.Hash.drawn rule state count).num i = number (string (L state) i) := by
  show KL.Hash.coin rule state count i = _
  rw [KL.Hash.coin, if_pos hi, if_pos h]
  rw [← Quick.Run.L_length] at h
  rw [Quick.Run.short8 _ _ _ 8 i rfl rfl, Quick.Run.rd32_eq, List.drop_zero, List.take_of_length_le h.le, Quick.Run.bytes_ofBytes _ h,
    HashCore.hInput, if_pos (by simp only [List.length_append, h, Quick.Run.le_length]), string, plain_blake2b]
  exact ((Quick.Run.ofLE_le ..).trans (Nat.mod_eq_of_lt (BitVec.isLt _))).symm

theorem drawn_bytes (rule) {state : ByteArray} (h : state.size = 32) {count lo n : ℕ} (hi : lo + n ≤ count) :
    L ((KL.Hash.drawn rule state count).bytes lo n) = strings (L state) lo n := by
  rw [KL.File.Drawn.ok]
  refine List.flatMap_congr fun i m => ?_
  rw [drawn_num rule h (by have := List.mem_range'_1.1 m; omega), littleEndian_number (string_length ..)]

end FV.Hash
