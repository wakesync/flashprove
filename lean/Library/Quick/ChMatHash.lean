-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part.
Quick/ChMatHash.lean: four short hashes at once. The loop over the four keeps its results in sums, for one pass of
vector instructions. six writes out again steps of ThirdParty/BLAKE2/Compress.lean (FlashProve 0.16.0's), so it follows, at one remove, blake2b-ref.c of the BLAKE2 reference source code package, Copyright 2012, Samuel Neves, used under CC0 1.0 Universal. Law: QuickProof/ChMatHash.
-/
import Quick.Wd
namespace Quick.Run
open HashCore
open _root_.Run.Blake2b (ChainingValue WorkVector IV ROUND)

/-- BLAKE2b of six words, len bytes in all. -/
@[inline] def six (m0 m1 m2 m3 m4 m5 len : UInt64) : Dig4 :=
  let v : WorkVector :=
    { v0 := 0x6a09e667f2bdc948, v1 := 0xbb67ae8584caa73b, v2 := 0x3c6ef372fe94f82b, v3 := 0xa54ff53a5f1d36f1,
      v4 := 0x510e527fade682d1, v5 := 0x9b05688c2b3e6c1f, v6 := 0x1f83d9abfb41bd6b, v7 := 0x5be0cd19137e2179,
      v8 := 0x6a09e667f3bcc908, v9 := 0xbb67ae8584caa73b, v10 := 0x3c6ef372fe94f82b, v11 := 0xa54ff53a5f1d36f1,
      v12 := 0x510e527fade682d1 ^^^ len, v13 := 0x9b05688c2b3e6c1f, v14 := 0xe07c265404be4294, v15 := 0x5be0cd19137e2179 }
  let v := ROUND m0 m1 m2 m3 m4 m5 0 0 0 0 0 0 0 0 0 0 v
  let v := ROUND 0 0 m4 0 0 0 0 0 m1 0 m0 m2 0 0 m5 m3 v
  let v := ROUND 0 0 0 m0 m5 m2 0 0 0 0 m3 0 0 m1 0 m4 v
  let v := ROUND 0 0 m3 m1 0 0 0 0 m2 0 m5 0 m4 m0 0 0 v
  let v := ROUND 0 m0 m5 0 m2 m4 0 0 0 m1 0 0 0 0 m3 0 v
  let v := ROUND m2 0 0 0 m0 0 0 m3 m4 0 0 m5 0 0 m1 0 v
  let v := ROUND 0 m5 m1 0 0 0 m4 0 m0 0 0 m3 0 m2 0 0 v
  let v := ROUND 0 0 0 0 0 m1 m3 0 m5 m0 0 m4 0 0 m2 0 v
  let v := ROUND 0 0 0 0 0 m3 m0 0 0 m2 0 0 m1 m4 0 m5 v
  let v := ROUND 0 m2 0 m4 0 0 m1 m5 0 0 0 0 m3 0 0 m0 v
  let v := ROUND m0 m1 m2 m3 m4 m5 0 0 0 0 0 0 0 0 0 0 v
  let v := ROUND 0 0 m4 0 0 0 0 0 m1 0 m0 m2 0 0 m5 m3 v
  ⟨0x6a09e667f2bdc948 ^^^ v.v0 ^^^ v.v8, 0xbb67ae8584caa73b ^^^ v.v1 ^^^ v.v9, 0x3c6ef372fe94f82b ^^^ v.v2 ^^^ v.v10,
    0xa54ff53a5f1d36f1 ^^^ v.v3 ^^^ v.v11⟩

structure D16 where
  (w00 w01 w02 w03 w10 w11 w12 w13 w20 w21 w22 w23 w30 w31 w32 w33 : UInt64)

@[inline] def only (i j x : UInt64) : UInt64 := if i = j then x else 0

/-- The digests of cells n, .., n + 3 from i on. -/
def four (m0 m1 m2 m3 a s k c len n i w00 w01 w02 w03 w10 w11 w12 w13 w20 w21 w22 w23 w30 w31 w32 w33 : UInt64) : D16 :=
  if _h : i < 4 then
    let d := six m0 m1 m2 m3 (a + ((n + i) <<< s)) ((((n + i) >>> 32) &&& k) + c) len
    four m0 m1 m2 m3 a s k c len n (i + 1) (w00 + only i 0 d.w0) (w01 + only i 0 d.w1) (w02 + only i 0 d.w2) (w03 + only i 0 d.w3)
      (w10 + only i 1 d.w0) (w11 + only i 1 d.w1) (w12 + only i 1 d.w2) (w13 + only i 1 d.w3)
      (w20 + only i 2 d.w0) (w21 + only i 2 d.w1) (w22 + only i 2 d.w2) (w23 + only i 2 d.w3)
      (w30 + only i 3 d.w0) (w31 + only i 3 d.w1) (w32 + only i 3 d.w2) (w33 + only i 3 d.w3)
  else ⟨w00, w01, w02, w03, w10, w11, w12, w13, w20, w21, w22, w23, w30, w31, w32, w33⟩
termination_by 4 - i.toNat
decreasing_by
  have := UInt64.lt_iff_toNat_lt.1 _h
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at *
  omega

theorem size_uset (b : ByteArray) (i : USize) (v : UInt8) (h) : (b.uset i v h).size = b.size := by
  cases b; simp [ByteArray.uset, ByteArray.size]
/-- Writes a word at byte i + k. -/
@[inline] def stU (b : ByteArray) (i k : USize) (w : UInt64) {n : Nat} (h : i.toNat + n ≤ b.size) (hk : k.toNat + 8 ≤ n := by simp) :
    {c : ByteArray // c.size = b.size} :=
  have h := uadd_le k 8 h hk
  ⟨(((((((b.uset (i + k) w.toUInt8 (by omega)).uset
    (i + k + 1) (w >>> 8).toUInt8 (by simp only [size_uset]; exact uadd_lt 1 h (by simp))).uset
    (i + k + 2) (w >>> 16).toUInt8 (by simp only [size_uset]; exact uadd_lt 2 h (by simp))).uset
    (i + k + 3) (w >>> 24).toUInt8 (by simp only [size_uset]; exact uadd_lt 3 h (by simp))).uset
    (i + k + 4) (w >>> 32).toUInt8 (by simp only [size_uset]; exact uadd_lt 4 h (by simp))).uset
    (i + k + 5) (w >>> 40).toUInt8 (by simp only [size_uset]; exact uadd_lt 5 h (by simp))).uset
    (i + k + 6) (w >>> 48).toUInt8 (by simp only [size_uset]; exact uadd_lt 6 h (by simp))).uset
    (i + k + 7) (w >>> 56).toUInt8 (by simp only [size_uset]; exact uadd_lt 7 h (by simp)), by simp only [size_uset]⟩

/-- Four digests behind b. -/
@[inline] def push128 (b : ByteArray) (d : @& D16) : ByteArray :=
  if b.size < 4000000000 then
    let i := b.usize &&& 0xFFFFFFFF
    let b := pushZ b 128
    if h0 : i.toNat + 128 ≤ b.size then
      let b1 := stU b i 0 d.w00 h0
      have h1 : i.toNat + 128 ≤ b1.1.size := Nat.le_trans h0 (Nat.le_of_eq b1.2.symm)
      let b2 := stU b1.1 i 8 d.w01 h1
      have h2 : i.toNat + 128 ≤ b2.1.size := Nat.le_trans h1 (Nat.le_of_eq b2.2.symm)
      let b3 := stU b2.1 i 16 d.w02 h2
      have h3 : i.toNat + 128 ≤ b3.1.size := Nat.le_trans h2 (Nat.le_of_eq b3.2.symm)
      let b4 := stU b3.1 i 24 d.w03 h3
      have h4 : i.toNat + 128 ≤ b4.1.size := Nat.le_trans h3 (Nat.le_of_eq b4.2.symm)
      let b5 := stU b4.1 i 32 d.w10 h4
      have h5 : i.toNat + 128 ≤ b5.1.size := Nat.le_trans h4 (Nat.le_of_eq b5.2.symm)
      let b6 := stU b5.1 i 40 d.w11 h5
      have h6 : i.toNat + 128 ≤ b6.1.size := Nat.le_trans h5 (Nat.le_of_eq b6.2.symm)
      let b7 := stU b6.1 i 48 d.w12 h6
      have h7 : i.toNat + 128 ≤ b7.1.size := Nat.le_trans h6 (Nat.le_of_eq b7.2.symm)
      let b8 := stU b7.1 i 56 d.w13 h7
      have h8 : i.toNat + 128 ≤ b8.1.size := Nat.le_trans h7 (Nat.le_of_eq b8.2.symm)
      let b9 := stU b8.1 i 64 d.w20 h8
      have h9 : i.toNat + 128 ≤ b9.1.size := Nat.le_trans h8 (Nat.le_of_eq b9.2.symm)
      let b10 := stU b9.1 i 72 d.w21 h9
      have h10 : i.toNat + 128 ≤ b10.1.size := Nat.le_trans h9 (Nat.le_of_eq b10.2.symm)
      let b11 := stU b10.1 i 80 d.w22 h10
      have h11 : i.toNat + 128 ≤ b11.1.size := Nat.le_trans h10 (Nat.le_of_eq b11.2.symm)
      let b12 := stU b11.1 i 88 d.w23 h11
      have h12 : i.toNat + 128 ≤ b12.1.size := Nat.le_trans h11 (Nat.le_of_eq b12.2.symm)
      let b13 := stU b12.1 i 96 d.w30 h12
      have h13 : i.toNat + 128 ≤ b13.1.size := Nat.le_trans h12 (Nat.le_of_eq b13.2.symm)
      let b14 := stU b13.1 i 104 d.w31 h13
      have h14 : i.toNat + 128 ≤ b14.1.size := Nat.le_trans h13 (Nat.le_of_eq b14.2.symm)
      let b15 := stU b14.1 i 112 d.w32 h14
      have h15 : i.toNat + 128 ≤ b15.1.size := Nat.le_trans h14 (Nat.le_of_eq b15.2.symm)
      let b16 := stU b15.1 i 120 d.w33 h15
      have h16 : i.toNat + 128 ≤ b16.1.size := Nat.le_trans h15 (Nat.le_of_eq b16.2.symm)
      b16.1
    else b
  else
    push32 (push32 (push32 (push32 b ⟨d.w00, d.w01, d.w02, d.w03⟩) ⟨d.w10, d.w11, d.w12, d.w13⟩) ⟨d.w20, d.w21, d.w22, d.w23⟩)
      ⟨d.w30, d.w31, d.w32, d.w33⟩

def cells4 (h0 h1 h2 h3 a s k c len : UInt64) : Nat → UInt64 → ByteArray → ByteArray
  | 0, _, b => b
  | m + 1, n, b => cells4 h0 h1 h2 h3 a s k c len m (n + 4) (push128 b (four h0 h1 h2 h3 a s k c len n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))

def cellsGoQ (hf : Nat) (k : DrawKind) (h : Dig4) (tag m n : Nat) (b : ByteArray) : ByteArray :=
  if hf = 0 then cellsGo hf k h tag m n b else
  let q := m / 4
  let b :=
    if k.use = 12 then cells4 h.w0 h.w1 h.w2 h.w3 (tag.toUInt64 &&& 0xffffffff) 32 0xffffffffffffffff 0xc00000000 45 q n.toUInt64 b
    else if k.use = 5 then cells4 h.w0 h.w1 h.w2 h.w3 (tag.toUInt64 <<< (32 : UInt64)) 0 0 5 41 q n.toUInt64 b
    else cells4 h.w0 h.w1 h.w2 h.w3 0 0 0 8 41 q n.toUInt64 b
  cellsGo hf k h tag (m % 4) (n + 4 * q) b

end Quick.Run
