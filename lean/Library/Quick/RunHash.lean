-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part.
Quick/RunHash.lean: the hash on arrays and on words. Digests are four machine words (Dig4); short inputs are hashed from words.
compT and blocksQ write out again steps of ThirdParty/BLAKE2/Compress.lean and Hash.lean (FlashProve 0.16.0's), so they follow, at one
remove, blake2b-ref.c of the BLAKE2 reference source code package, Copyright 2012, Samuel Neves, used under CC0 1.0 Universal.
Laws: QuickProof/RunHash.
-/
import HashCore.Hash
import HashCore.Oracle
import Lean
namespace Quick.Run
open HashCore
open _root_.Run.Blake2b (ChainingValue WorkVector IV ROUND compress load64Plain firstState incrementCounter setLastblock)

/-- The bytes of an array. -/
abbrev L (a : ByteArray) : Bytes := a.data.toList

/-- compress of ThirdParty/BLAKE2/Compress.lean written out again with words as arguments, so that nothing is allocated for them:
the block, the two words of the count and the mark of the last block; f1 is 0. -/
@[noinline] def compT (s : @& ChainingValue) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t0 t1 f0 : UInt64) : ChainingValue :=
  let v : WorkVector :=
    { v0 := s.h0, v1 := s.h1, v2 := s.h2, v3 := s.h3,
      v4 := s.h4, v5 := s.h5, v6 := s.h6, v7 := s.h7,
      v8 := IV.h0,
      v9 := IV.h1,
      v10 := IV.h2,
      v11 := IV.h3,
      v12 := IV.h4 ^^^ t0,
      v13 := IV.h5 ^^^ t1,
      v14 := IV.h6 ^^^ f0,
      v15 := IV.h7 ^^^ 0 }
  let v := ROUND m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 v
  let v := ROUND m14 m10 m4 m8 m9 m15 m13 m6 m1 m12 m0 m2 m11 m7 m5 m3 v
  let v := ROUND m11 m8 m12 m0 m5 m2 m15 m13 m10 m14 m3 m6 m7 m1 m9 m4 v
  let v := ROUND m7 m9 m3 m1 m13 m12 m11 m14 m2 m6 m5 m10 m4 m0 m15 m8 v
  let v := ROUND m9 m0 m5 m7 m2 m4 m10 m15 m14 m1 m11 m12 m6 m8 m3 m13 v
  let v := ROUND m2 m12 m6 m10 m0 m11 m8 m3 m4 m13 m7 m5 m15 m14 m1 m9 v
  let v := ROUND m12 m5 m1 m15 m14 m13 m4 m10 m0 m7 m6 m3 m9 m2 m8 m11 v
  let v := ROUND m13 m11 m7 m14 m12 m1 m3 m9 m5 m0 m15 m4 m8 m6 m2 m10 v
  let v := ROUND m6 m15 m14 m9 m11 m3 m0 m8 m12 m2 m13 m7 m1 m4 m10 m5 v
  let v := ROUND m10 m2 m8 m4 m7 m6 m1 m5 m15 m11 m9 m14 m3 m12 m13 m0 v
  let v := ROUND m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 v
  let v := ROUND m14 m10 m4 m8 m9 m15 m13 m6 m1 m12 m0 m2 m11 m7 m5 m3 v
  { h0 := s.h0 ^^^ v.v0 ^^^ v.v8,
    h1 := s.h1 ^^^ v.v1 ^^^ v.v9,
    h2 := s.h2 ^^^ v.v2 ^^^ v.v10,
    h3 := s.h3 ^^^ v.v3 ^^^ v.v11,
    h4 := s.h4 ^^^ v.v4 ^^^ v.v12,
    h5 := s.h5 ^^^ v.v5 ^^^ v.v13,
    h6 := s.h6 ^^^ v.v6 ^^^ v.v14,
    h7 := s.h7 ^^^ v.v7 ^^^ v.v15 }

/-- The word f0 of the state: all ones at the last block. -/
@[inline] def mark (last : Bool) : UInt64 := if last then 0xffffffffffffffff else 0

/-- The same at a count t below 2^64. -/
@[inline] def compW (s : @& ChainingValue) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t : UInt64) (last : Bool) : ChainingValue :=
  compT s m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 t 0 (mark last)

theorem uadd_lt {b : ByteArray} {u : USize} {n : Nat} (k : USize) (h : u.toNat + n ≤ b.size) (hk : k.toNat < n) :
    (u + k).toNat < b.size := by
  have := Nat.mod_le (u.toNat + k.toNat) (2 ^ System.Platform.numBits)
  rw [USize.toNat_add]; omega

theorem uadd_le {b : ByteArray} {u : USize} {n : Nat} (k : USize) (m : Nat) (h : u.toNat + n ≤ b.size) (hk : k.toNat + m ≤ n) :
    (u + k).toNat + m ≤ b.size := by
  have := Nat.mod_le (u.toNat + k.toNat) (2 ^ System.Platform.numBits)
  rw [USize.toNat_add]; omega

/-- The word at a machine offset. -/
@[inline] def rdU (b : @& ByteArray) (u : USize) (h : u.toNat + 8 ≤ b.size) : UInt64 :=
  (b.uget u (by omega)).toUInt64 ||| ((b.uget (u + 1) (uadd_lt 1 h (by simp))).toUInt64 <<< 8)
    ||| ((b.uget (u + 2) (uadd_lt 2 h (by simp))).toUInt64 <<< 16)
    ||| ((b.uget (u + 3) (uadd_lt 3 h (by simp))).toUInt64 <<< 24)
    ||| ((b.uget (u + 4) (uadd_lt 4 h (by simp))).toUInt64 <<< 32)
    ||| ((b.uget (u + 5) (uadd_lt 5 h (by simp))).toUInt64 <<< 40)
    ||| ((b.uget (u + 6) (uadd_lt 6 h (by simp))).toUInt64 <<< 48)
    ||| ((b.uget (u + 7) (uadd_lt 7 h (by simp))).toUInt64 <<< 56)

theorem toUSize_le (n : Nat) : n.toUSize.toNat ≤ n := by
  simp only [Nat.toUSize_eq, USize.toNat_ofNat']; exact Nat.mod_le _ _

/-- Whether an array's size is a machine word (always, at run time). -/
@[inline] def small (b : @& ByteArray) : Bool := b.usize.toNat == b.size

@[noinline] def rdSlow (b : @& ByteArray) (o : @& Nat) : UInt64 := load64Plain b o

/-- load64Plain by one load. -/
@[inline] def rd8 (b : @& ByteArray) (o : Nat) : UInt64 :=
  if h : o + 8 ≤ b.size ∧ small b then rdU b o.toUSize (by have := toUSize_le o; omega) else rdSlow b o

/-- compress on the block at offset off. -/
def compressT (s : ChainingValue) (b : ByteArray) (off : Nat) (t0 t1 f0 : UInt64) : ChainingValue :=
  if h : off + 128 ≤ b.size ∧ small b then
    let u := off.toUSize
    have hu : u.toNat + 128 ≤ b.size := Nat.le_trans (Nat.add_le_add_right (toUSize_le off) _) h.1
    compT s (rdU b (u + 0) (uadd_le 0 8 hu (by simp)))
      (rdU b (u + 8) (uadd_le 8 8 hu (by simp)))
      (rdU b (u + 16) (uadd_le 16 8 hu (by simp)))
      (rdU b (u + 24) (uadd_le 24 8 hu (by simp)))
      (rdU b (u + 32) (uadd_le 32 8 hu (by simp)))
      (rdU b (u + 40) (uadd_le 40 8 hu (by simp)))
      (rdU b (u + 48) (uadd_le 48 8 hu (by simp)))
      (rdU b (u + 56) (uadd_le 56 8 hu (by simp)))
      (rdU b (u + 64) (uadd_le 64 8 hu (by simp)))
      (rdU b (u + 72) (uadd_le 72 8 hu (by simp)))
      (rdU b (u + 80) (uadd_le 80 8 hu (by simp)))
      (rdU b (u + 88) (uadd_le 88 8 hu (by simp)))
      (rdU b (u + 96) (uadd_le 96 8 hu (by simp)))
      (rdU b (u + 104) (uadd_le 104 8 hu (by simp)))
      (rdU b (u + 112) (uadd_le 112 8 hu (by simp)))
      (rdU b (u + 120) (uadd_le 120 8 hu (by simp))) t0 t1 f0
  else (compress ⟨s, t0, t1, f0, 0⟩ (Blake.blockPlain b off)).h

/-- The first chaining value for a digest of 64 bytes and no key. -/
def iv : ChainingValue := (firstState 0 64).h

@[inline] def out4 (s : ChainingValue) : Dig4 := ⟨s.h0, s.h1, s.h2, s.h3⟩
/-- The digest of four words. -/
def toDig (w : @& Dig4) : Dig := digOf w.w0 w.w1 w.w2 w.w3

def zeros128 : ByteArray := (List.replicate 128 0).toByteArray
/-- n zero bytes, at most 128, behind b. -/
@[inline] def pushZ (b : ByteArray) (n : Nat) : ByteArray := zeros128.copySlice 0 b b.size n false
/-- The n bytes of a from o, behind b. -/
@[inline] def pushS (b : ByteArray) (a : @& ByteArray) (o n : Nat) : ByteArray := a.copySlice o b b.size n false

/-- n whole blocks from offset off, then the last block, of rest bytes. -/
def blocksQ (b : @& ByteArray) (rest : UInt64) : Nat → Nat → ChainingValue → UInt64 → UInt64 → ChainingValue
  | 0, off, s, t0, t1 =>
    let S := setLastblock (incrementCounter ⟨s, t0, t1, 0, 0⟩ rest)
    compressT s b off S.t0 S.t1 S.f0
  | n + 1, off, s, t0, t1 =>
    let S := incrementCounter ⟨s, t0, t1, 0, 0⟩ 128
    blocksQ b rest n (off + 128) (compressT s b off S.t0 S.t1 0) S.t0 S.t1

def blake2bW (input : ByteArray) : Dig4 :=
  let l := spreadArray input
  let n := (l.size - 1) / 128
  let rest := l.size - 128 * n
  out4 (blocksQ (pushZ l (128 - rest)) rest.toUInt64 n 0 iv 0 0)

def blake2bBQ (l : ByteArray) : Dig := toDig (blake2bW l)

/-- hashOf hf on an array, as words. -/
def hashW (hf : Nat) (b : ByteArray) : Dig4 := if hf = 0 then (blake2bB b).w4 else blake2bW b

/-- A word's eight bytes behind b. -/
@[inline] def push8 (b : ByteArray) (w : UInt64) : ByteArray :=
  (((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push
    (w >>> 40).toUInt8).push (w >>> 48).toUInt8).push (w >>> 56).toUInt8
/-- A digest's bytes behind b. -/
def push32 (b : ByteArray) (d : @& Dig4) : ByteArray := push8 (push8 (push8 (push8 b d.w0) d.w1) d.w2) d.w3
/-- w bytes of n, low byte first, behind b. -/
def pushLE (b : ByteArray) : Nat → Nat → ByteArray
  | 0, _ => b
  | w + 1, n => pushLE (b.push n.toUInt8) w (n >>> 8)
/-- A list's bytes behind b. -/
def pushL (b : ByteArray) : Bytes → ByteArray
  | [] => b
  | x :: l => pushL (b.push x) l
/-- hInput on an array. -/
@[inline] def hIn (u : Nat) (x : ByteArray) : ByteArray :=
  if x.size % 2 = 0 then x.push u.toUInt8 else (x.push 0).push (u + 128).toUInt8
/-- An empty array with room for n bytes and the padding. -/
@[inline] def room (n : Nat) : ByteArray := ByteArray.emptyWithCapacity (n + 136)

/-- The digest at place o. -/
@[inline] def rd32 (a : @& ByteArray) (o : Nat) : Dig4 := ⟨rd8 a o, rd8 a (o + 8), rd8 a (o + 16), rd8 a (o + 24)⟩

/-- The digest of a node. -/
def nodeW (hf : Nat) (l r : @& Dig4) : Dig4 :=
  if hf = 0 then hashW hf (push32 (push32 (room 64) l) r)
  else out4 (compW iv l.w0 l.w1 l.w2 l.w3 r.w0 r.w1 r.w2 r.w3 0 0 0 0 0 0 0 0 64 true)

/-- BLAKE2b of a digest and two more words, len bytes in all. -/
@[inline] def short (h : @& Dig4) (m4 m5 len : UInt64) : Dig4 := out4 (compW iv h.w0 h.w1 h.w2 h.w3 m4 m5 0 0 0 0 0 0 0 0 0 0 len true)

/-- The digest of a cell of a draw. -/
def cellW (hf : Nat) (k : DrawKind) (h : @& Dig4) (tag n : Nat) : Dig4 :=
  if hf = 0 then (blake2b (cellInput k (toDig h) tag n)).w4
  else if k.use = 12 then
    short h ((tag.toUInt64 &&& (0xffffffff : UInt64)) + (n.toUInt64 <<< (32 : UInt64))) ((n.toUInt64 >>> (32 : UInt64)) + 0xc00000000) 45
  else if k.use = 5 then short h ((tag.toUInt64 <<< (32 : UInt64)) + n.toUInt64) 5 41
  else short h n.toUInt64 8 41

end Quick.Run
