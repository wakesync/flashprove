-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part.
Quick/ChAidNz.lean: the noise sum on vector registers. A word's entry is found with no branch, eq is split at nine variables, and the
low table stands in 32-bit limbs, 16 entries side by side. Law: QuickProof/ChAidNz.
-/
import Quick.RunNoise8
namespace Quick.Nz
open HashCore Quick.Nets Quick.Run

/-- The place of W's entry: its side, how far its distance k from the end is shifted up (10 and 5 bits), and then k's top 15 bits of 30. -/
@[inline] def idx (W : UInt64) : UInt64 :=
  let x := W ^^^ ((W >>> 31) * 0xFFFFFFFF)
  let s := x >>> 30
  let k := x ^^^ (s * 0x7FFFFFFF)
  let c := (k - 0x100000) >>> 63
  let k := k <<< (c * 10)
  let d := (k - 0x2000000) >>> 63
  (((s * 4 + c * 2 + d) <<< 15) + ((k <<< (d * 5)) >>> 15)) &&& 0x3FFFF

/-- A word with the entry of those at place h. -/
def rep (h : Nat) : Nat :=
  let k := h % 32768 * 32768 / 2 ^ (h / 32768 % 4 * 5)
  if h < 131072 then k else 0x7FFFFFFF - k

structure Tb where
  a : Array UInt32
  ok : 262144 ≤ a.size

def tbIf (a : Array UInt32) (ok : Bool) : Option Tb := if h : 262144 ≤ a.size ∧ ok then some ⟨a, h.1⟩ else none
def tbOf (tn : @& Array Nat) : Option Tb := tbIf (fill 262144 fun h => (entU tn (rep h).toUInt64).toUInt32) (tn.all (· < 33554432))

theorem tb_lt (t : Tb) (i : UInt64) : (i &&& 0x3FFFF).toUSize.toNat < t.a.size := by
  have := t.ok
  have h : (i &&& 0x3FFFF).toNat ≤ 0x3FFFF := by rw [UInt64.toNat_and]; exact Nat.and_le_right
  have := Nat.mod_le (i &&& 0x3FFFF).toNat (2 ^ System.Platform.numBits)
  rw [UInt64.toNat_toUSize]; omega

@[inline] def Tb.at (t : @& Tb) (i : UInt64) : UInt64 := (t.a.uget (i &&& 0x3FFFF).toUSize (tb_lt t i)).toUInt64

/-- 16 field words by limbs. -/
structure Blk where
  (b0_0 b0_1 b0_2 b0_3 b0_4 b0_5 b0_6 b0_7 b0_8 b0_9 b0_10 b0_11 b0_12 b0_13 b0_14 b0_15 : UInt64)
  (b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 b1_6 b1_7 b1_8 b1_9 b1_10 b1_11 b1_12 b1_13 b1_14 b1_15 : UInt64)
  (b2_0 b2_1 b2_2 b2_3 b2_4 b2_5 b2_6 b2_7 b2_8 b2_9 b2_10 b2_11 b2_12 b2_13 b2_14 b2_15 : UInt64)
  (b3_0 b3_1 b3_2 b3_3 b3_4 b3_5 b3_6 b3_7 b3_8 b3_9 b3_10 b3_11 b3_12 b3_13 b3_14 b3_15 : UInt64)
  (b4_0 b4_1 b4_2 b4_3 b4_4 b4_5 b4_6 b4_7 b4_8 b4_9 b4_10 b4_11 b4_12 b4_13 b4_14 b4_15 : UInt64)
  deriving Inhabited

def limb (a : F) (l : Nat) : UInt64 := (a.val / 2 ^ (32 * l) % 4294967296).toUInt64
def blkOf (e : @& Array F) (o : Nat) : Blk :=
  ⟨limb e[o + 0]! 0, limb e[o + 1]! 0, limb e[o + 2]! 0, limb e[o + 3]! 0, limb e[o + 4]! 0, limb e[o + 5]! 0, limb e[o + 6]! 0, limb e[o + 7]! 0, limb e[o + 8]! 0, limb e[o + 9]! 0, limb e[o + 10]! 0, limb e[o + 11]! 0, limb e[o + 12]! 0, limb e[o + 13]! 0, limb e[o + 14]! 0, limb e[o + 15]! 0,
   limb e[o + 0]! 1, limb e[o + 1]! 1, limb e[o + 2]! 1, limb e[o + 3]! 1, limb e[o + 4]! 1, limb e[o + 5]! 1, limb e[o + 6]! 1, limb e[o + 7]! 1, limb e[o + 8]! 1, limb e[o + 9]! 1, limb e[o + 10]! 1, limb e[o + 11]! 1, limb e[o + 12]! 1, limb e[o + 13]! 1, limb e[o + 14]! 1, limb e[o + 15]! 1,
   limb e[o + 0]! 2, limb e[o + 1]! 2, limb e[o + 2]! 2, limb e[o + 3]! 2, limb e[o + 4]! 2, limb e[o + 5]! 2, limb e[o + 6]! 2, limb e[o + 7]! 2, limb e[o + 8]! 2, limb e[o + 9]! 2, limb e[o + 10]! 2, limb e[o + 11]! 2, limb e[o + 12]! 2, limb e[o + 13]! 2, limb e[o + 14]! 2, limb e[o + 15]! 2,
   limb e[o + 0]! 3, limb e[o + 1]! 3, limb e[o + 2]! 3, limb e[o + 3]! 3, limb e[o + 4]! 3, limb e[o + 5]! 3, limb e[o + 6]! 3, limb e[o + 7]! 3, limb e[o + 8]! 3, limb e[o + 9]! 3, limb e[o + 10]! 3, limb e[o + 11]! 3, limb e[o + 12]! 3, limb e[o + 13]! 3, limb e[o + 14]! 3, limb e[o + 15]! 3,
   limb e[o + 0]! 4, limb e[o + 1]! 4, limb e[o + 2]! 4, limb e[o + 3]! 4, limb e[o + 4]! 4, limb e[o + 5]! 4, limb e[o + 6]! 4, limb e[o + 7]! 4, limb e[o + 8]! 4, limb e[o + 9]! 4, limb e[o + 10]! 4, limb e[o + 11]! 4, limb e[o + 12]! 4, limb e[o + 13]! 4, limb e[o + 14]! 4, limb e[o + 15]! 4⟩

/-- Sums by limb, in four lanes. -/
structure Ac where
  (a0_0 a0_1 a0_2 a0_3 : UInt64)
  (a1_0 a1_1 a1_2 a1_3 : UInt64)
  (a2_0 a2_1 a2_2 a2_3 : UInt64)
  (a3_0 a3_1 a3_2 a3_3 : UInt64)
  (a4_0 a4_1 a4_2 a4_3 : UInt64)

@[inline] def m32 (t b : UInt64) : UInt64 := t * (b &&& 0xFFFFFFFF)

@[noinline] def mac (s : Ac) (t : @& Tb) (v : @& Ws) (b : @& Blk) : Ac :=
  let t0 := t.at v.w0
  let t1 := t.at v.w1
  let t2 := t.at v.w2
  let t3 := t.at v.w3
  let t4 := t.at v.w4
  let t5 := t.at v.w5
  let t6 := t.at v.w6
  let t7 := t.at v.w7
  let t8 := t.at v.w8
  let t9 := t.at v.w9
  let t10 := t.at v.w10
  let t11 := t.at v.w11
  let t12 := t.at v.w12
  let t13 := t.at v.w13
  let t14 := t.at v.w14
  let t15 := t.at v.w15
  { s with
    a0_0 := s.a0_0 + (m32 t0 b.b0_0 + m32 t4 b.b0_4 + m32 t8 b.b0_8 + m32 t12 b.b0_12)
    a0_1 := s.a0_1 + (m32 t1 b.b0_1 + m32 t5 b.b0_5 + m32 t9 b.b0_9 + m32 t13 b.b0_13)
    a0_2 := s.a0_2 + (m32 t2 b.b0_2 + m32 t6 b.b0_6 + m32 t10 b.b0_10 + m32 t14 b.b0_14)
    a0_3 := s.a0_3 + (m32 t3 b.b0_3 + m32 t7 b.b0_7 + m32 t11 b.b0_11 + m32 t15 b.b0_15)
    a1_0 := s.a1_0 + (m32 t0 b.b1_0 + m32 t4 b.b1_4 + m32 t8 b.b1_8 + m32 t12 b.b1_12)
    a1_1 := s.a1_1 + (m32 t1 b.b1_1 + m32 t5 b.b1_5 + m32 t9 b.b1_9 + m32 t13 b.b1_13)
    a1_2 := s.a1_2 + (m32 t2 b.b1_2 + m32 t6 b.b1_6 + m32 t10 b.b1_10 + m32 t14 b.b1_14)
    a1_3 := s.a1_3 + (m32 t3 b.b1_3 + m32 t7 b.b1_7 + m32 t11 b.b1_11 + m32 t15 b.b1_15)
    a2_0 := s.a2_0 + (m32 t0 b.b2_0 + m32 t4 b.b2_4 + m32 t8 b.b2_8 + m32 t12 b.b2_12)
    a2_1 := s.a2_1 + (m32 t1 b.b2_1 + m32 t5 b.b2_5 + m32 t9 b.b2_9 + m32 t13 b.b2_13)
    a2_2 := s.a2_2 + (m32 t2 b.b2_2 + m32 t6 b.b2_6 + m32 t10 b.b2_10 + m32 t14 b.b2_14)
    a2_3 := s.a2_3 + (m32 t3 b.b2_3 + m32 t7 b.b2_7 + m32 t11 b.b2_11 + m32 t15 b.b2_15)
    a3_0 := s.a3_0 + (m32 t0 b.b3_0 + m32 t4 b.b3_4 + m32 t8 b.b3_8 + m32 t12 b.b3_12)
    a3_1 := s.a3_1 + (m32 t1 b.b3_1 + m32 t5 b.b3_5 + m32 t9 b.b3_9 + m32 t13 b.b3_13)
    a3_2 := s.a3_2 + (m32 t2 b.b3_2 + m32 t6 b.b3_6 + m32 t10 b.b3_10 + m32 t14 b.b3_14)
    a3_3 := s.a3_3 + (m32 t3 b.b3_3 + m32 t7 b.b3_7 + m32 t11 b.b3_11 + m32 t15 b.b3_15)
    a4_0 := s.a4_0 + (m32 t0 b.b4_0 + m32 t4 b.b4_4 + m32 t8 b.b4_8 + m32 t12 b.b4_12)
    a4_1 := s.a4_1 + (m32 t1 b.b4_1 + m32 t5 b.b4_5 + m32 t9 b.b4_9 + m32 t13 b.b4_13)
    a4_2 := s.a4_2 + (m32 t2 b.b4_2 + m32 t6 b.b4_6 + m32 t10 b.b4_10 + m32 t14 b.b4_14)
    a4_3 := s.a4_3 + (m32 t3 b.b4_3 + m32 t7 b.b4_7 + m32 t11 b.b4_11 + m32 t15 b.b4_15) }

@[noinline] def p32 (l : Nat) : F := F.ofNat (2 ^ (32 * l))
@[noinline] def P0 : F := p32 0
@[noinline] def P1 : F := p32 1
@[noinline] def P2 : F := p32 2
@[noinline] def P3 : F := p32 3
@[noinline] def P4 : F := p32 4
@[noinline] def P5 : F := p32 5
/-- The four lanes' halves added apart: a lane holds 128 products of an entry under 2^25 and a limb. -/
@[inline] def two (s : Acc) (p q : F) (a b c d : UInt64) : Acc :=
  (s.macU p ((a &&& 0xFFFFFFFF) + (b &&& 0xFFFFFFFF) + (c &&& 0xFFFFFFFF) + (d &&& 0xFFFFFFFF))).macU q ((a >>> 32) + (b >>> 32) + (c >>> 32) + (d >>> 32))

def Ac.val (s : @& Ac) : F :=
  (two (two (two (two (two (Acc.zero) P0 P1 s.a0_0 s.a0_1 s.a0_2 s.a0_3) P1 P2 s.a1_0 s.a1_1 s.a1_2 s.a1_3) P2 P3 s.a2_0 s.a2_1 s.a2_2 s.a2_3) P3 P4 s.a3_0 s.a3_1 s.a3_2 s.a3_3) P4 P5 s.a4_0 s.a4_1 s.a4_2 s.a4_3).fin

end Quick.Nz
