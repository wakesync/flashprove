-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part.
Quick/NzH.lean: the noise sum of a row whose numbers come from BLAKE2b with a 64-byte digest. One compression gives 16 words, four run
side by side; the table and the sums are Quick/SpNz's. six8 writes out again steps of ThirdParty/BLAKE2/Compress.lean (FlashProve 0.16.0's), so it follows, at one remove, blake2b-ref.c of the BLAKE2 reference source code package, Copyright 2012, Samuel Neves, used under CC0 1.0 Universal. Law: QuickProof/NzH.
-/
import Quick.SpNz
import Quick.ChMatHash
set_option autoImplicit false
namespace Quick.Nz
open HashCore Quick.Nets Quick.Run
open _root_.Run.Blake2b (ChainingValue WorkVector IV ROUND)

/-- BLAKE2b with a 64-byte digest of five words and the byte 64: 41 bytes. -/
@[inline] def six8 (m0 m1 m2 m3 m4 : UInt64) : ChainingValue :=
  let v : WorkVector :=
    { v0 := 0x6a09e667f2bdc948, v1 := 0xbb67ae8584caa73b, v2 := 0x3c6ef372fe94f82b, v3 := 0xa54ff53a5f1d36f1,
      v4 := 0x510e527fade682d1, v5 := 0x9b05688c2b3e6c1f, v6 := 0x1f83d9abfb41bd6b, v7 := 0x5be0cd19137e2179,
      v8 := 0x6a09e667f3bcc908, v9 := 0xbb67ae8584caa73b, v10 := 0x3c6ef372fe94f82b, v11 := 0xa54ff53a5f1d36f1,
      v12 := 0x510e527fade682f8, v13 := 0x9b05688c2b3e6c1f, v14 := 0xe07c265404be4294, v15 := 0x5be0cd19137e2179 }
  let v := ROUND m0 m1 m2 m3 m4 64 0 0 0 0 0 0 0 0 0 0 v
  let v := ROUND 0 0 m4 0 0 0 0 0 m1 0 m0 m2 0 0 64 m3 v
  let v := ROUND 0 0 0 m0 64 m2 0 0 0 0 m3 0 0 m1 0 m4 v
  let v := ROUND 0 0 m3 m1 0 0 0 0 m2 0 64 0 m4 m0 0 0 v
  let v := ROUND 0 m0 64 0 m2 m4 0 0 0 m1 0 0 0 0 m3 0 v
  let v := ROUND m2 0 0 0 m0 0 0 m3 m4 0 0 64 0 0 m1 0 v
  let v := ROUND 0 64 m1 0 0 0 m4 0 m0 0 0 m3 0 m2 0 0 v
  let v := ROUND 0 0 0 0 0 m1 m3 0 64 m0 0 m4 0 0 m2 0 v
  let v := ROUND 0 0 0 0 0 m3 m0 0 0 m2 0 0 m1 m4 0 64 v
  let v := ROUND 0 m2 0 m4 0 0 m1 64 0 0 0 0 m3 0 0 m0 v
  let v := ROUND m0 m1 m2 m3 m4 64 0 0 0 0 0 0 0 0 0 0 v
  let v := ROUND 0 0 m4 0 0 0 0 0 m1 0 m0 m2 0 0 64 m3 v
  ⟨0x6a09e667f2bdc948 ^^^ v.v0 ^^^ v.v8, 0xbb67ae8584caa73b ^^^ v.v1 ^^^ v.v9, 0x3c6ef372fe94f82b ^^^ v.v2 ^^^ v.v10, 0xa54ff53a5f1d36f1 ^^^ v.v3 ^^^ v.v11,
    0x510e527fade682d1 ^^^ v.v4 ^^^ v.v12, 0x9b05688c2b3e6c1f ^^^ v.v5 ^^^ v.v13, 0x1f83d9abfb41bd6b ^^^ v.v6 ^^^ v.v14, 0x5be0cd19137e2179 ^^^ v.v7 ^^^ v.v15⟩

/-- The u32 number j of a digest, j below 16. -/
@[inline] def pick (d : ChainingValue) (j : UInt64) : UInt64 :=
  let x := if j < 8 then (if j < 4 then (if j < 2 then d.h0 else d.h1) else (if j < 6 then d.h2 else d.h3))
    else (if j < 12 then (if j < 10 then d.h4 else d.h5) else (if j < 14 then d.h6 else d.h7))
  if j &&& 1 = 0 then lo x else x >>> 32

/-- The number of word w at the place a (below 2^32), under the key's four words. -/
@[noinline] def hwU (m0 m1 m2 m3 a w : UInt64) : UInt64 := pick (six8 m0 m1 m2 m3 (a + ((w >>> 4) <<< 32))) (w &&& 15)

/-- A key of 32 bytes. -/
structure Key where
  (m0 m1 m2 m3 : UInt64)

@[noinline] def keyOf (S : @& Nat) : Key := ⟨S.toUInt64, (S >>> 64).toUInt64, (S >>> 128).toUInt64, (S >>> 192).toUInt64⟩

@[inline] def Key.at (K : @& Key) (pos v : Nat) : UInt64 := hwU K.m0 K.m1 K.m2 K.m3 (lo pos.toUInt64) v.toUInt64

structure D32 where
  (w00 w01 w02 w03 w04 w05 w06 w07 w10 w11 w12 w13 w14 w15 w16 w17 w20 w21 w22 w23 w24 w25 w26 w27 w30 w31 w32 w33 w34 w35 w36 w37 : UInt64)
/-- The digests of blocks n, .., n + 3 from i on. The loop keeps its results in sums, so that it becomes one pass of vector instructions. -/
def four8 (m0 m1 m2 m3 a n i w00 w01 w02 w03 w04 w05 w06 w07 w10 w11 w12 w13 w14 w15 w16 w17 w20 w21 w22 w23 w24 w25 w26 w27 w30 w31 w32 w33 w34 w35 w36 w37 : UInt64) : D32 :=
  if _h : i < 4 then
    let d := six8 m0 m1 m2 m3 (a + ((n + i) <<< 32))
    four8 m0 m1 m2 m3 a n (i + 1) (w00 + only i 0 d.h0) (w01 + only i 0 d.h1) (w02 + only i 0 d.h2) (w03 + only i 0 d.h3) (w04 + only i 0 d.h4) (w05 + only i 0 d.h5) (w06 + only i 0 d.h6) (w07 + only i 0 d.h7) (w10 + only i 1 d.h0) (w11 + only i 1 d.h1) (w12 + only i 1 d.h2) (w13 + only i 1 d.h3) (w14 + only i 1 d.h4) (w15 + only i 1 d.h5) (w16 + only i 1 d.h6) (w17 + only i 1 d.h7) (w20 + only i 2 d.h0) (w21 + only i 2 d.h1) (w22 + only i 2 d.h2) (w23 + only i 2 d.h3) (w24 + only i 2 d.h4) (w25 + only i 2 d.h5) (w26 + only i 2 d.h6) (w27 + only i 2 d.h7) (w30 + only i 3 d.h0) (w31 + only i 3 d.h1) (w32 + only i 3 d.h2) (w33 + only i 3 d.h3) (w34 + only i 3 d.h4) (w35 + only i 3 d.h5) (w36 + only i 3 d.h6) (w37 + only i 3 d.h7)
  else ⟨w00, w01, w02, w03, w04, w05, w06, w07, w10, w11, w12, w13, w14, w15, w16, w17, w20, w21, w22, w23, w24, w25, w26, w27, w30, w31, w32, w33, w34, w35, w36, w37⟩
termination_by 4 - i.toNat
decreasing_by
  have := UInt64.lt_iff_toNat_lt.1 _h
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at *
  omega

@[noinline] def ix8 (o : Ix) (x0 x1 x2 x3 x4 x5 x6 x7 : UInt64) : Ix := 
  { o with
    w0 := idx32 x0.toUInt32
    w1 := idx32 (x0 >>> 32).toUInt32
    w2 := idx32 x1.toUInt32
    w3 := idx32 (x1 >>> 32).toUInt32
    w4 := idx32 x2.toUInt32
    w5 := idx32 (x2 >>> 32).toUInt32
    w6 := idx32 x3.toUInt32
    w7 := idx32 (x3 >>> 32).toUInt32
    w8 := idx32 x4.toUInt32
    w9 := idx32 (x4 >>> 32).toUInt32
    w10 := idx32 x5.toUInt32
    w11 := idx32 (x5 >>> 32).toUInt32
    w12 := idx32 x6.toUInt32
    w13 := idx32 (x6 >>> 32).toUInt32
    w14 := idx32 x7.toUInt32
    w15 := idx32 (x7 >>> 32).toUInt32
    ok := all16 idx32_lt }
@[noinline] def macN (s : Sm) (t : @& Tb) (v : @& Ix) (b : @& Bl) : Sm := mac2 s t v b
structure O2 where
  o : Ix
  s : Sm
def goH (t : @& Tb) (m0 m1 m2 m3 a : UInt64) : @& List Bl → UInt64 → Ix → Sm → O2
  | b0 :: b1 :: b2 :: b3 :: r, n, o, s =>
    let d := four8 m0 m1 m2 m3 a n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    let o := ix8 o d.w00 d.w01 d.w02 d.w03 d.w04 d.w05 d.w06 d.w07
    let s := macN s t o b0
    let o := ix8 o d.w10 d.w11 d.w12 d.w13 d.w14 d.w15 d.w16 d.w17
    let s := macN s t o b1
    let o := ix8 o d.w20 d.w21 d.w22 d.w23 d.w24 d.w25 d.w26 d.w27
    let s := macN s t o b2
    let o := ix8 o d.w30 d.w31 d.w32 d.w33 d.w34 d.w35 d.w36 d.w37
    let s := macN s t o b3
    goH t m0 m1 m2 m3 a r (n + 4) o s
  | _, _, o, s => ⟨o, s⟩
@[noinline] def sm0 (z : UInt64) : Sm := ⟨z, z, z, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

end Quick.Nz
