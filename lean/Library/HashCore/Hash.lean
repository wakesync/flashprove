-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part.
HashCore/Hash.lean: the first 32 bytes of BLAKE2b with a 64-byte digest and no key. The definitions run the programs; only statements on programs read them.

BLAKE2b is that of FlashProve 0.16.0: ThirdParty/BLAKE2/Compress.lean, Hash.lean and WordsThm.lean are its
lean/Run/Blake2b files of these names. blockPlain below is MessageBlock.ofBytesPlain of its SaltedPlain.lean, and
blake2b and blake2bB write out the arm without a key of state (ThirdParty/BLAKE2/Hash.lean). These follow, at one
remove, what that file names as its source: blake2b-ref.c, blake2.h and blake2-impl.h of the BLAKE2 reference
source code package (reference C implementations), Copyright 2012, Samuel Neves, used under CC0 1.0 Universal
(SPDX: CC0-1.0). The head of ThirdParty/BLAKE2/Compress.lean has the package's own notice.
-/
import HashCore.Fast.Defs
import HashCore.Blake2b.WordsThm
namespace HashCore
namespace Blake
open _root_.Run.Blake2b

/-- The 128 bytes at offset off of a as sixteen words, read with natural-number indices; a byte at or beyond the end of a reads as 0. -/
def blockPlain (a : ByteArray) (off : Nat) : MessageBlock :=
  { m0 := load64Plain a (off + 8 * 0),
    m1 := load64Plain a (off + 8 * 1),
    m2 := load64Plain a (off + 8 * 2),
    m3 := load64Plain a (off + 8 * 3),
    m4 := load64Plain a (off + 8 * 4),
    m5 := load64Plain a (off + 8 * 5),
    m6 := load64Plain a (off + 8 * 6),
    m7 := load64Plain a (off + 8 * 7),
    m8 := load64Plain a (off + 8 * 8),
    m9 := load64Plain a (off + 8 * 9),
    m10 := load64Plain a (off + 8 * 10),
    m11 := load64Plain a (off + 8 * 11),
    m12 := load64Plain a (off + 8 * 12),
    m13 := load64Plain a (off + 8 * 13),
    m14 := load64Plain a (off + 8 * 14),
    m15 := load64Plain a (off + 8 * 15) }

theorem blockPlain_eq (a : ByteArray) (off : Nat) : blockPlain a off = MessageBlock.ofBytes a off := by
  unfold blockPlain MessageBlock.ofBytes
  simp only [load64_eq_plain]

end Blake

/-- What follows a moved input: 41 zero bytes and a byte 64. -/
def spreadTail : Bytes := List.replicate 41 0 ++ [64]

/-- An input of odd length that ends in the byte 64, as the noise's do, is moved out of their way; no step asks one. -/
def spreadBytes (l : Bytes) : Bytes := if l.length % 2 = 1 ∧ l.getLast? = some 64 then l ++ spreadTail else l

theorem spreadBytes_even {l : Bytes} (h : l.length % 2 = 0) : spreadBytes l = l := if_neg fun c => by omega

theorem spreadBytes_last {l : Bytes} {u : UInt8} (e : l.getLast? = some u) (h : u ≠ 64) : spreadBytes l = l :=
  if_neg fun c => h (Option.some.inj (e.symm.trans c.2))

/-- spreadBytes on an array. -/
@[inline] def spreadArray (data : ByteArray) : ByteArray :=
  if data.size % 2 = 1 ∧ data.get! (data.size - 1) = 64 then data ++ spreadTail.toByteArray else data

theorem spreadArray_eq (l : Bytes) : spreadArray l.toByteArray = (spreadBytes l).toByteArray := by
  have g : l.length % 2 = 1 → (l.toByteArray.get! (l.length - 1) = 64 ↔ l.getLast? = some 64) := fun h => by
    have p : l.length - 1 < l.length := by omega
    have d : l.toByteArray.data = l.toArray := by rw [← Array.toList_inj, List.toList_data_toByteArray]
    have e : l.toByteArray.get! (l.length - 1) = l[l.length - 1] := by
      show l.toByteArray.data[l.length - 1]! = _
      rw [d, List.getElem!_toArray, getElem!_pos l _ p]
    rw [e, List.getLast?_eq_getElem?, List.getElem?_eq_getElem p, Option.some_inj]
  unfold spreadArray spreadBytes
  rw [List.size_toByteArray]
  by_cases h : l.length % 2 = 1
  · by_cases c : l.getLast? = some 64
    · rw [if_pos ⟨h, (g h).2 c⟩, if_pos ⟨h, c⟩, List.toByteArray_append]
    · rw [if_neg fun x => c ((g h).1 x.2), if_neg fun x => c x.2]
  · rw [if_neg fun x => h x.1, if_neg fun x => h x.1]

/-- HB: the first 32 bytes of BLAKE2b with a 64-byte digest and no key, at the input as spreadBytes places it. -/
def blake2b (l : Bytes) : Dig :=
  let data := (spreadBytes l).toByteArray
  let s := (_root_.Run.Blake2b.message (fun j => Blake.blockPlain data (128 * j)) data.size
    (_root_.Run.Blake2b.firstState 0 64)).h
  BitVec.ofNat 256 (s.h0.toNat + (s.h1.toNat <<< 64) + (s.h2.toNat <<< 128) + (s.h3.toNat <<< 192))

/-- The digest of four words, low word first: three shifts and three sums, and no division. -/
def digOf (a b c d : UInt64) : Dig :=
  BitVec.ofNatLT (a.toNat + (b.toNat <<< 64) + (c.toNat <<< 128) + (d.toNat <<< 192)) (by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have hd := d.toNat_lt
    simp only [Nat.shiftLeft_eq]
    omega)

theorem digOf_eq (a b c d : UInt64) : digOf a b c d =
    BitVec.ofNat 256 (a.toNat + (b.toNat <<< 64) + (c.toNat <<< 128) + (d.toNat <<< 192)) := by
  unfold digOf
  exact BitVec.ofNatLT_eq_ofNat _

/-- blake2b on an array. -/
def blake2bB (input : ByteArray) : Dig :=
  let data := spreadArray input
  let s := (_root_.Run.Blake2b.message (fun j => _root_.Run.Blake2b.MessageBlock.ofBytes data (128 * j)) data.size
    (_root_.Run.Blake2b.firstState 0 64)).h
  digOf s.h0 s.h1 s.h2 s.h3

theorem blake2b_eq_B (l : Bytes) : blake2b l = blake2bB l.toByteArray := by
  simp only [blake2b, blake2bB, Blake.blockPlain_eq, digOf_eq, spreadArray_eq]

/-- blake2b with the digest made by digOf. -/
def blake2b.fast (l : Bytes) : Dig := blake2bB l.toByteArray

@[csimp] theorem blake2b_eq_fast : @blake2b = @blake2b.fast := by
  funext l
  exact blake2b_eq_B l

/-- HB: BLAKE2b. The case on hf chooses nothing. -/
def hashOf (hf : Nat) : Bytes → Dig := if hf = 0 then blake2b else blake2b

end HashCore
