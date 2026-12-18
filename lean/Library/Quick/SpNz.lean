-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part.
Quick/SpNz.lean: the noise sum of a seeded row in one loop. The keys lie ready in all lanes, a word's place in the table is found on
32-bit lanes, and it is read two steps later. Three spare words put the lanes on a 32-byte border. Law: QuickProof/SpNz.
-/
import Quick.ChAidNz
namespace Quick.Nz
open HashCore Quick.Nets Quick.Run

/-- All ones if k < c, both below 2^31. -/
@[inline] def below (k c : UInt32) : UInt32 := 0 - (decide (k.toInt32 < c.toInt32)).toUInt32

/-- idx. -/
@[inline] def idx32 (W : UInt32) : UInt32 :=
  let u : UInt32 := W ^^^ ((0 : UInt32) - (W <<< 1) >>> 31)
  let k : UInt32 := u &&& 0x3FFFFFFF
  let c : UInt32 := below k 0x100000
  let k : UInt32 := k <<< (c &&& 10)
  let d : UInt32 := below k 0x2000000
  (k <<< (d &&& 5)) >>> (15 : UInt32) ||| ((c &&& (0x10000 : UInt32)) + (d &&& (0x8000 : UInt32)) + (u >>> (14 : UInt32) &&& (0x20000 : UInt32)))

@[inline] def lo (x : UInt64) : UInt64 := x &&& 0xFFFFFFFF

/-- 16 places in the table. -/
structure Ix where
  (p0 p1 p2 : UInt64)
  (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32)
  ok : ∀ x ∈ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], x.toNat < 262144

theorem idx32_lt (W : UInt32) : (idx32 W).toNat < 262144 := by
  have e : ∀ x y : UInt32, (x &&& y).toNat ≤ y.toNat := fun x y => by rw [UInt32.toNat_and]; exact Nat.and_le_right
  have g : ∀ x a b c : UInt32, (x >>> (15 : UInt32) ||| ((a &&& (0x10000 : UInt32)) + (b &&& (0x8000 : UInt32)) + (c &&& (0x20000 : UInt32)))).toNat < 2 ^ 18 := by
    intro x a b c
    have := x.toNat_lt
    have : _ ≤ 0x10000 := e a 0x10000
    have : _ ≤ 0x8000 := e b 0x8000
    have : _ ≤ 0x20000 := e c 0x20000
    rw [UInt32.toNat_or]
    refine Nat.or_lt_two_pow ?_ ?_
    · rw [UInt32.toNat_shiftRight, show (15 : UInt32).toNat % 32 = 15 from rfl, Nat.shiftRight_eq_div_pow]; omega
    · rw [UInt32.toNat_add, UInt32.toNat_add]; omega
  exact g _ _ _ _

theorem all16 {p : UInt32 → Prop} {f : UInt32 → UInt32} (h : ∀ x, p (f x)) {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : UInt32} :
    ∀ x ∈ [f a0, f a1, f a2, f a3, f a4, f a5, f a6, f a7, f a8, f a9, f a10, f a11, f a12, f a13, f a14, f a15], p x := by
  simp [h]

structure Bl where
  (p0 p1 p2 : UInt64)
  (b0_0 b0_1 b0_2 b0_3 b0_4 b0_5 b0_6 b0_7 b0_8 b0_9 b0_10 b0_11 b0_12 b0_13 b0_14 b0_15 : UInt64)
  (b1_0 b1_1 b1_2 b1_3 b1_4 b1_5 b1_6 b1_7 b1_8 b1_9 b1_10 b1_11 b1_12 b1_13 b1_14 b1_15 : UInt64)
  (b2_0 b2_1 b2_2 b2_3 b2_4 b2_5 b2_6 b2_7 b2_8 b2_9 b2_10 b2_11 b2_12 b2_13 b2_14 b2_15 : UInt64)
  (b3_0 b3_1 b3_2 b3_3 b3_4 b3_5 b3_6 b3_7 b3_8 b3_9 b3_10 b3_11 b3_12 b3_13 b3_14 b3_15 : UInt64)
  (b4_0 b4_1 b4_2 b4_3 b4_4 b4_5 b4_6 b4_7 b4_8 b4_9 b4_10 b4_11 b4_12 b4_13 b4_14 b4_15 : UInt64)

@[noinline] def blOf (b : @& Blk) : Bl :=
  ⟨0, 0, 0, b.b0_0, b.b0_1, b.b0_2, b.b0_3, b.b0_4, b.b0_5, b.b0_6, b.b0_7, b.b0_8, b.b0_9, b.b0_10, b.b0_11, b.b0_12, b.b0_13, b.b0_14, b.b0_15,
   b.b1_0, b.b1_1, b.b1_2, b.b1_3, b.b1_4, b.b1_5, b.b1_6, b.b1_7, b.b1_8, b.b1_9, b.b1_10, b.b1_11, b.b1_12, b.b1_13, b.b1_14, b.b1_15,
   b.b2_0, b.b2_1, b.b2_2, b.b2_3, b.b2_4, b.b2_5, b.b2_6, b.b2_7, b.b2_8, b.b2_9, b.b2_10, b.b2_11, b.b2_12, b.b2_13, b.b2_14, b.b2_15,
   b.b3_0, b.b3_1, b.b3_2, b.b3_3, b.b3_4, b.b3_5, b.b3_6, b.b3_7, b.b3_8, b.b3_9, b.b3_10, b.b3_11, b.b3_12, b.b3_13, b.b3_14, b.b3_15,
   b.b4_0, b.b4_1, b.b4_2, b.b4_3, b.b4_4, b.b4_5, b.b4_6, b.b4_7, b.b4_8, b.b4_9, b.b4_10, b.b4_11, b.b4_12, b.b4_13, b.b4_14, b.b4_15⟩

structure Sm where
  (p0 p1 p2 : UInt64)
  (a0_0 a0_1 a0_2 a0_3 : UInt64)
  (a1_0 a1_1 a1_2 a1_3 : UInt64)
  (a2_0 a2_1 a2_2 a2_3 : UInt64)
  (a3_0 a3_1 a3_2 a3_3 : UInt64)
  (a4_0 a4_1 a4_2 a4_3 : UInt64)

theorem tb_lt32 (t : Tb) {i : UInt32} (h : i.toNat < 262144) : i.toUSize.toNat < t.a.size := by
  have := t.ok
  rw [UInt32.toNat_toUSize]; omega

@[inline] def Tb.rd (t : @& Tb) (i : UInt32) (h : i.toNat < 262144) : UInt64 := (t.a.uget i.toUSize (tb_lt32 t h)).toUInt64

@[inline] def mac2 (s : Sm) (t : @& Tb) (v : @& Ix) (b : @& Bl) : Sm :=
  let t0 := t.rd v.w0 (v.ok _ (by simp))
  let t1 := t.rd v.w1 (v.ok _ (by simp))
  let t2 := t.rd v.w2 (v.ok _ (by simp))
  let t3 := t.rd v.w3 (v.ok _ (by simp))
  let t4 := t.rd v.w4 (v.ok _ (by simp))
  let t5 := t.rd v.w5 (v.ok _ (by simp))
  let t6 := t.rd v.w6 (v.ok _ (by simp))
  let t7 := t.rd v.w7 (v.ok _ (by simp))
  let t8 := t.rd v.w8 (v.ok _ (by simp))
  let t9 := t.rd v.w9 (v.ok _ (by simp))
  let t10 := t.rd v.w10 (v.ok _ (by simp))
  let t11 := t.rd v.w11 (v.ok _ (by simp))
  let t12 := t.rd v.w12 (v.ok _ (by simp))
  let t13 := t.rd v.w13 (v.ok _ (by simp))
  let t14 := t.rd v.w14 (v.ok _ (by simp))
  let t15 := t.rd v.w15 (v.ok _ (by simp))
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

@[inline] def Sm.ac (s : @& Sm) : Ac := ⟨s.a0_0, s.a0_1, s.a0_2, s.a0_3, s.a1_0, s.a1_1, s.a1_2, s.a1_3, s.a2_0, s.a2_1, s.a2_2, s.a2_3, s.a3_0, s.a3_1, s.a3_2, s.a3_3, s.a4_0, s.a4_1, s.a4_2, s.a4_3⟩
@[inline] def Sm.val (s : @& Sm) : F :=
  (two (two (two (two (two (Acc.zero) P0 P1 s.a0_0 s.a0_1 s.a0_2 s.a0_3) P1 P2 s.a1_0 s.a1_1 s.a1_2 s.a1_3) P2 P3 s.a2_0 s.a2_1 s.a2_2 s.a2_3) P3 P4 s.a3_0 s.a3_1 s.a3_2 s.a3_3) P4 P5 s.a4_0 s.a4_1 s.a4_2 s.a4_3).fin

@[noinline] def ix0 (z : UInt64) : Ix := ⟨z, z, z, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, by simp⟩

end Quick.Nz
