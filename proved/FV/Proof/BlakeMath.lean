-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- BLAKE2b-512 of a list of bytes, block by block. Nothing here speaks of Rust. Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part. -/
import FaceProof.CompilerBase
import QuickProof.RunHash
import HashCore.Hash64
open Run.Blake2b (ChainingValue compress updateBlocks)
open HashCore (ofLE le blake2bWide)
open FlashProve.Compiler (littleEndian number)
namespace FV.Blake

/-! ## Lists that go on with zeros -/

theorem getD_append (a b : List UInt8) (i) : (a ++ b).getD i 0 = if i < a.length then a.getD i 0 else b.getD (i - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
theorem getD_take (a : List UInt8) (n i) : (a.take n).getD i 0 = if i < n then a.getD i 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; split <;> rfl
theorem getD_drop (a : List UInt8) (n i) : (a.drop n).getD i 0 = a.getD (n + i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem getD_zeros (n i) : (List.replicate n (0 : UInt8)).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem getD_past {a : List UInt8} {i} (h : a.length ≤ i) : a.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
theorem ext_getD {a b : List UInt8} (n : a.length = b.length) (h : ∀ i < a.length, a.getD i 0 = b.getD i 0) : a = b :=
  List.ext_getElem n fun i p q => by simpa [p, q] using h i p

@[simp] theorem littleEndian_length (k n) : (littleEndian k n).length = k := Quick.Run.le_length k n
theorem number_littleEndian (k n) : number (littleEndian k n) = n % 2 ^ (8 * k) := Quick.Run.ofLE_le k n
theorem littleEndian_number {l : List UInt8} {k} (h : l.length = k) : littleEndian k (number l) = l := h ▸ Quick.Run.le_ofLE l
theorem littleEndian_mod (k n) : littleEndian k (n % 2 ^ (8 * k)) = littleEndian k n := by
  rw [← number_littleEndian, littleEndian_number (littleEndian_length ..)]

/-! ## Words -/

def word (l : List UInt8) (o : ℕ) : UInt64 := .ofNat ((List.range 8).map fun j => (l.getD (o + j) 0).toNat * 256 ^ j).sum

theorem number_take (l : List UInt8) (o) : ∀ n, number ((l.drop o).take n) = ((List.range n).map fun j => (l.getD (o + j) 0).toNat * 256 ^ j).sum
  | 0 => rfl
  | n + 1 => by
    have := (l.getD (o + n) 0).toNat_lt
    rw [List.sum_range_succ, ← number_take l o n, show number = ofLE from rfl, Quick.Run.ofLE_take, Quick.Run.ofLE_take, Quick.Run.pow8_succ,
      Nat.mul_comm 256, Nat.mod_mul, ← Quick.Run.ofLE_drop, List.drop_drop, Quick.Run.ofLE_drop_step l (o + n), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt this, Nat.pow_mul, Nat.mul_comm]

theorem word_toNat (l o) : (word l o).toNat = number ((l.drop o).take 8) := by
  rw [word, ← number_take, UInt64.toNat_ofNat', show number = ofLE from rfl, Quick.Run.ofLE_take, Nat.mod_mod]

theorem word_congr {a b o p} (h : ∀ j < 8, a.getD (o + j) 0 = b.getD (p + j) 0) : word a o = word b p := by
  rw [word, word, List.map_congr_left fun j m => by rw [h j (List.mem_range.1 m)]]

theorem word_past {l : List UInt8} {o} (h : l.length ≤ o) : word l o = 0 :=
  word_congr (b := []) (p := 0) fun _ _ => getD_past (by omega)

theorem load_eq (l : List UInt8) (o) : Run.Blake2b.load64Plain l.toByteArray o = word l o := UInt64.toNat_inj.1 <| by
  rw [Quick.Run.rd_toNat, word_toNat, Quick.Run.L_toByteArray]; exact (Quick.Run.ofLE_take _ 8).symm

/-- Half a block. -/
def half (l : List UInt8) (o : ℕ) : ChainingValue :=
  ⟨word l o, word l (o + 8), word l (o + 16), word l (o + 24), word l (o + 32), word l (o + 40), word l (o + 48), word l (o + 56)⟩

theorem half_congr {a b o p} (h : ∀ j < 64, a.getD (o + j) 0 = b.getD (p + j) 0) : half a o = half b p := by
  have e (k) (hk : k ≤ 56) : word a (o + k) = word b (p + k) := word_congr fun j _ => by
    rw [Nat.add_assoc, Nat.add_assoc]; exact h _ (by omega)
  simp (disch := decide) only [half, e, show word a o = word b p from e 0 (by decide)]

theorem half_past {l : List UInt8} {o} (h : l.length ≤ o) : half l o = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  simp (disch := omega) only [half, word_past]

/-! ## Blocks -/

def F (h a b : ChainingValue) (length mark : UInt64) : ChainingValue :=
  (compress ⟨h, length, 0, mark, 0⟩ ⟨a.h0, a.h1, a.h2, a.h3, a.h4, a.h5, a.h6, a.h7, b.h0, b.h1, b.h2, b.h3, b.h4, b.h5, b.h6, b.h7⟩).h

/-- The chaining value after k blocks, none of them the last. -/
def chain (l : List UInt8) : ℕ → ChainingValue
  | 0 => Quick.Run.iv
  | k + 1 => F (chain l k) (half l (128 * k)) (half l (128 * k + 64)) (.ofNat (128 * k + 128)) 0

theorem chain_congr {a b} : ∀ {k}, (∀ i < 128 * k, a.getD i 0 = b.getD i 0) → chain a k = chain b k
  | 0, _ => rfl
  | k + 1, h => by
    rw [chain, chain, chain_congr fun i _ => h i (by omega), half_congr (o := 128 * k) fun j _ => h _ (by omega),
      half_congr (o := 128 * k + 64) fun j _ => h _ (by omega)]

theorem compress_block (h t f) (l : List UInt8) (o) :
    compress ⟨h, t, 0, f, 0⟩ (HashCore.Blake.blockPlain l.toByteArray o) = ⟨F h (half l o) (half l (o + 64)) t f, t, 0, f, 0⟩ := by
  rw [Quick.Run.compress_eta]
  simp only [F, half, HashCore.Blake.blockPlain, load_eq, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]

theorem increment (h) {a b : ℕ} (lt : a + b < 2 ^ 64) :
    Run.Blake2b.incrementCounter ⟨h, .ofNat a, 0, 0, 0⟩ (.ofNat b) = ⟨h, .ofNat (a + b), 0, 0, 0⟩ := by
  have : ¬ UInt64.ofNat (a + b) < .ofNat b := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega
  simp only [Run.Blake2b.incrementCounter, ← UInt64.ofNat_add, if_neg this]; rfl

theorem blocks_eq (l : List UInt8) : ∀ n k, 128 * (k + n) < 2 ^ 64 →
    updateBlocks (fun j => HashCore.Blake.blockPlain l.toByteArray (128 * j)) n k ⟨chain l k, .ofNat (128 * k), 0, 0, 0⟩ =
      ⟨chain l (k + n), .ofNat (128 * (k + n)), 0, 0, 0⟩
  | 0, _, _ => rfl
  | n + 1, k, h => by
    rw [updateBlocks, show (128 : UInt64) = .ofNat 128 from rfl, increment _ (by omega), compress_block,
      show k + (n + 1) = k + 1 + n by omega, ← blocks_eq l n (k + 1) (by omega), chain, Nat.mul_succ]

/-- Block k is the last. -/
theorem wide_eq {l : List UInt8} {k} (lt : l.length < 2 ^ 64) (e : (l.length - 1) / 128 = k) :
    blake2bWide l = F (chain l k) (half l (128 * k)) (half l (128 * k + 64)) (.ofNat l.length) 0xffffffffffffffff := by
  have b := blocks_eq l k 0 (by omega)
  rw [Nat.zero_add] at b
  simp only [blake2bWide, Run.Blake2b.message, List.size_toByteArray, e, Run.Blake2b.finalBlock, Nat.toUInt64_eq]
  rw [show Run.Blake2b.firstState 0 64 = ⟨chain l 0, .ofNat (128 * 0), 0, 0, 0⟩ from rfl, b, increment _ (by omega),
    show 128 * k + (l.length - 128 * k) = l.length by omega]
  simp only [Run.Blake2b.setLastblock, compress_block]

/-! ## The digest -/

def out (h : ChainingValue) : List UInt8 :=
  littleEndian 8 h.h0.toNat ++ (littleEndian 8 h.h1.toNat ++ (littleEndian 8 h.h2.toNat ++ littleEndian 8 h.h3.toNat))
@[simp] theorem out_length (h) : (out h).length = 32 := by simp [out]

/-- The first half of BLAKE2b-512. -/
def standard (l : List UInt8) : List UInt8 := out (blake2bWide l)

theorem out_eq (s : ChainingValue) :
    HashCore.Dig.bytes (.ofNat 256 (s.h0.toNat + (s.h1.toNat <<< 64) + (s.h2.toNat <<< 128) + (s.h3.toNat <<< 192))) = out s := by
  rw [← Quick.Run.bytes_ofBytes _ (out_length s), HashCore.Dig.ofBytes, Quick.Run.shifts_eq]
  refine congrArg (fun n => HashCore.Dig.bytes (.ofNat 256 n)) ?_
  have := s.h0.toNat_lt; have := s.h1.toNat_lt; have := s.h2.toNat_lt; have := s.h3.toNat_lt
  simp only [out, show littleEndian = le from rfl, Quick.Run.ofLE_append, Quick.Run.ofLE_le, Quick.Run.le_length]
  omega

theorem blake2b_bytes (l) : (HashCore.blake2b l).bytes = standard (HashCore.spreadBytes l) := by
  rw [standard, ← out_eq]; simp only [HashCore.blake2b, blake2bWide]

attribute [irreducible] F
end FV.Blake
