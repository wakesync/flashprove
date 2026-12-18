-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCore/Fast/Prim.lean: fast twins of the definitions of HashCore/Prim.lean, each proved equal.
-/
import HashCore.Prim
namespace HashCore

/-! ## Field arithmetic on the words -/

set_option exponentiation.threshold 300

namespace F
unseal add sub mul neg ofNat ofLt val
@[inline] def lo27 (t : UInt64) : UInt64 := t &&& 0x7FFFFFF
@[inline] def hi27 (t : UInt64) : UInt64 := t >>> 27
@[inline] def lo54 (t : UInt64) : UInt64 := t &&& 0x3FFFFFFFFFFFFF
@[inline] def hi54 (t : UInt64) : UInt64 := t >>> 54
@[inline] def lo25 (t : UInt64) : UInt64 := t &&& 0x1FFFFFF
@[inline] def hi25 (t : UInt64) : UInt64 := t >>> 25
theorem lo27_n (t : UInt64) : (lo27 t).toNat = t.toNat % 2 ^ 27 := by
  rw [lo27, UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 27
theorem lo54_n (t : UInt64) : (lo54 t).toNat = t.toNat % 2 ^ 54 := by
  rw [lo54, UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 54
theorem lo25_n (t : UInt64) : (lo25 t).toNat = t.toNat % 2 ^ 25 := by
  rw [lo25, UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 25
theorem hi27_n (t : UInt64) : (hi27 t).toNat = t.toNat / 2 ^ 27 := by
  rw [hi27, UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 27
theorem hi54_n (t : UInt64) : (hi54 t).toNat = t.toNat / 2 ^ 54 := by
  rw [hi54, UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 54
theorem hi25_n (t : UInt64) : (hi25 t).toNat = t.toNat / 2 ^ 25 := by
  rw [hi25, UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 25
theorem add_n {a b : UInt64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) (h : x + y < 2 ^ 64) : (a + b).toNat = x + y := by
  rw [UInt64.toNat_add, ha, hb]; exact Nat.mod_eq_of_lt h
theorem mul_n {a b : UInt64} (ha : a.toNat < 2 ^ 27) (hb : b.toNat < 2 ^ 27) :
    (a * b).toNat = a.toNat * b.toNat ∧ (a * b).toNat < 2 ^ 54 := by
  have h : a.toNat * b.toNat < 2 ^ 27 * 2 ^ 27 := Nat.mul_lt_mul'' ha hb
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, h⟩

theorem mulc (a c : UInt64) (k : Nat) (hc : c.toNat = k) (h : a.toNat * k < 2 ^ 64) : (a * c).toNat = a.toNat * k := by
  rw [UInt64.toNat_mul, hc]; exact Nat.mod_eq_of_lt h
theorem acc1 {x : UInt64} {X : Nat} (h : x.toNat = X ∧ x.toNat < 2 ^ 54) : x.toNat = X ∧ x.toNat < 1 * 2 ^ 54 := by omega
theorem acc {s x : UInt64} {S X n : Nat} (hn : n ≤ 6) (hs : s.toNat = S ∧ s.toNat < n * 2 ^ 54) (h : x.toNat = X ∧ x.toNat < 2 ^ 54) :
    (s + x).toNat = S + X ∧ (s + x).toNat < (n + 1) * 2 ^ 54 := by
  have := add_n hs.1 h.1 (by omega); omega
theorem accE {s : UInt64} {S n : Nat} (hn : n ≤ 6) (hs : s.toNat = S ∧ s.toNat < n * 2 ^ 54) : s.toNat = S ∧ s.toNat < 2 ^ 57 := by omega
theorem sp27 (x : UInt64) : x.toNat = (lo27 x).toNat + 2 ^ 27 * (hi27 x).toNat := by rw [lo27_n, hi27_n]; omega

/-- Three words in base 2 ^ 54, not yet carried. -/
structure W3 where
  (x0 x1 x2 : UInt64)
/-- Their number. -/
def W3.n (x : W3) : Nat := x.x0.toNat + 2 ^ 54 * x.x1.toNat + 2 ^ 108 * x.x2.toNat
/-- Small enough for red. -/
def W3.Ok (x : W3) : Prop := x.x1.toNat < 2 ^ 63 ∧ x.n < 2 * p

/-- The carries of three words. -/
@[inline] def car (x : W3) : W3 :=
  let y1 := x.x1 + hi54 x.x0
  ⟨lo54 x.x0, lo54 y1, x.x2 + hi54 y1⟩
theorem car_ok {x : W3} (h1 : x.x1.toNat < 2 ^ 63) (h2 : x.n < 2 ^ 162) :
    (car x).x0.toNat < 2 ^ 54 ∧ (car x).x1.toNat < 2 ^ 54 ∧ (car x).n = x.n := by
  obtain ⟨x0, x1, x2⟩ := x
  have b0 := x0.toNat_lt
  simp only [W3.n] at h1 h2
  have e1 := add_n (a := x1) rfl (hi54_n x0) (by omega)
  have e2 := add_n (a := x2) rfl (hi54_n (x1 + hi54 x0)) (by omega)
  simp only [car, W3.n, lo54_n, e2, e1]
  omega

/-- The words of a number below 2 p, less p if it is at least p. -/
@[inline] def redW (x : W3) : W3 :=
  let c := car x
  let d := car ⟨c.x0 + 90194313215, c.x1, c.x2⟩
  if d.x2 < 4503599627370496 then c else ⟨d.x0, d.x1, d.x2 - 4503599627370496⟩
theorem redW_ok {x : W3} (h : x.Ok) :
    (redW x).x0.toNat < 2 ^ 54 ∧ (redW x).x1.toNat < 2 ^ 54 ∧ (redW x).n = x.n % p := by
  obtain ⟨h1, h2⟩ := h
  rw [p_lit] at h2 ⊢
  obtain ⟨c0, c1, c2⟩ := car_ok h1 (by omega)
  have e0 : ((car x).x0 + 90194313215).toNat = (car x).x0.toNat + 90194313215 := add_n rfl rfl (by omega)
  have hn : (⟨(car x).x0 + 90194313215, (car x).x1, (car x).x2⟩ : W3).n = x.n + 90194313215 := by
    rw [← c2]; simp only [W3.n, e0]; omega
  obtain ⟨d0, d1, d2⟩ := car_ok (x := ⟨(car x).x0 + 90194313215, (car x).x1, (car x).x2⟩) (by simp only; omega) (by omega)
  rw [hn] at d2
  simp only [redW]
  generalize car ⟨(car x).x0 + 90194313215, (car x).x1, (car x).x2⟩ = d at d0 d1 d2
  simp only [W3.n] at d2
  split
  · rename_i g
    have g' : d.x2.toNat < 4503599627370496 := UInt64.lt_iff_toNat_lt.1 g
    refine ⟨c0, c1, ?_⟩
    rw [c2]; simp only [W3.n] at h2 ⊢; omega
  · rename_i g
    have g' : ¬ d.x2.toNat < 4503599627370496 := fun k => g (UInt64.lt_iff_toNat_lt.2 k)
    have e : (d.x2 - 4503599627370496).toNat = d.x2.toNat - 4503599627370496 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show 4503599627370496 ≤ _; omega))
    refine ⟨d0, d1, ?_⟩
    simp only [W3.n, e] at h2 ⊢; omega

/-- The field word of carried words below p. -/
@[inline] def mkW (r : W3) (h : r.x0.toNat < 2 ^ 54 ∧ r.x1.toNat < 2 ^ 54 ∧ r.n < p) : F := ⟨r.x0, r.x1, r.x2, h⟩
theorem mkW_val (r : W3) (h) : (mkW r h).val = r.n := rfl
/-- The field word of three words. -/
@[inline] def red (x : W3) (h : x.Ok) : F :=
  mkW (redW x) ⟨(redW_ok h).1, (redW_ok h).2.1, Nat.lt_of_le_of_lt (Nat.le_of_eq (redW_ok h).2.2) (Nat.mod_lt _ p_pos)⟩
theorem red_val (x : W3) (h : x.Ok) : (red x h).val = x.n % p := (mkW_val _ _).trans (redW_ok h).2.2

theorem addW_ok (a b : F) : (⟨a.w0 + b.w0, a.w1 + b.w1, a.w2 + b.w2⟩ : W3).Ok ∧
    (⟨a.w0 + b.w0, a.w1 + b.w1, a.w2 + b.w2⟩ : W3).n = a.val + b.val := by
  have ha := a.ok; have hb := b.ok
  rw [p_lit] at ha hb
  have e0 := add_n (a := a.w0) (b := b.w0) rfl rfl (by omega)
  have e1 := add_n (a := a.w1) (b := b.w1) rfl rfl (by omega)
  have e2 := add_n (a := a.w2) (b := b.w2) rfl rfl (by omega)
  simp only [W3.Ok, W3.n, val, e0, e1, e2, p_lit]
  omega
/-- Addition on the words. -/
def add.fast (a b : F) : F := red ⟨a.w0 + b.w0, a.w1 + b.w1, a.w2 + b.w2⟩ (addW_ok a b).1

/-- p - b on the words: its top word takes the carries first. -/
@[inline] def subW (a b : F) : W3 :=
  let c := car ⟨a.w0 + 36028706824650753 - b.w0, a.w1 + 36028797018963966 - b.w1, a.w2 + 4503599627370494⟩
  ⟨c.x0, c.x1, c.x2 - b.w2⟩
theorem subW_ok (a b : F) : (subW a b).Ok ∧ (subW a b).n = p - b.val + a.val := by
  have ha := a.ok; have hb := b.ok
  rw [p_lit] at ha hb
  have e0 : (a.w0 + 36028706824650753).toNat = a.w0.toNat + 36028706824650753 := add_n rfl rfl (by omega)
  have e1 : (a.w1 + 36028797018963966).toNat = a.w1.toNat + 36028797018963966 := add_n rfl rfl (by omega)
  have e2 : (a.w2 + 4503599627370494).toNat = a.w2.toNat + 4503599627370494 := add_n rfl rfl (by omega)
  have f0 := UInt64.toNat_sub_of_le (a.w0 + 36028706824650753) b.w0 (UInt64.le_iff_toNat_le.2 (by omega))
  have f1 := UInt64.toNat_sub_of_le (a.w1 + 36028797018963966) b.w1 (UInt64.le_iff_toNat_le.2 (by omega))
  obtain ⟨c0, c1, c2⟩ := car_ok (x := ⟨a.w0 + 36028706824650753 - b.w0, a.w1 + 36028797018963966 - b.w1, a.w2 + 4503599627370494⟩)
    (by simp only; omega) (by simp only [W3.n]; omega)
  simp only [subW, W3.Ok]
  generalize car _ = c at c0 c1 c2
  simp only [W3.n, f0, f1, e0, e1, e2] at c2
  have f2 := UInt64.toNat_sub_of_le c.x2 b.w2 (UInt64.le_iff_toNat_le.2 (by omega))
  simp only [W3.n, val, f2, p_lit]
  omega
/-- Subtraction on the words. -/
def sub.fast (a b : F) : F := red (subW a b) (subW_ok a b).1

/-- The columns of a product of six limbs of 27 bits by six. -/
structure C11 where
  (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : UInt64)
@[inline] def cols (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : UInt64) : C11 :=
  ⟨a0 * b0,
    a0 * b1 + a1 * b0,
    a0 * b2 + a1 * b1 + a2 * b0,
    a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0,
    a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0,
    a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0,
    a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1,
    a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2,
    a3 * b5 + a4 * b4 + a5 * b3,
    a4 * b5 + a5 * b4,
    a5 * b5⟩
def C11.n (c : C11) : Nat := c.t0.toNat + 2 ^ 27 * c.t1.toNat + 2 ^ 54 * c.t2.toNat + 2 ^ 81 * c.t3.toNat + 2 ^ 108 * c.t4.toNat + 2 ^ 135 * c.t5.toNat + 2 ^ 162 * c.t6.toNat + 2 ^ 189 * c.t7.toNat + 2 ^ 216 * c.t8.toNat + 2 ^ 243 * c.t9.toNat + 2 ^ 270 * c.t10.toNat
def C11.Ok (c : C11) : Prop := c.t0.toNat < 2 ^ 57 ∧ c.t1.toNat < 2 ^ 57 ∧ c.t2.toNat < 2 ^ 57 ∧ c.t3.toNat < 2 ^ 57 ∧ c.t4.toNat < 2 ^ 57 ∧ c.t5.toNat < 2 ^ 57 ∧ c.t6.toNat < 2 ^ 57 ∧ c.t7.toNat < 2 ^ 57 ∧ c.t8.toNat < 2 ^ 57 ∧ c.t9.toNat < 2 ^ 57 ∧ c.t10.toNat < 2 ^ 57
theorem cols_ok {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : UInt64}
    (ha0 : a0.toNat < 2 ^ 27) (hb0 : b0.toNat < 2 ^ 27) (ha1 : a1.toNat < 2 ^ 27) (hb1 : b1.toNat < 2 ^ 27) (ha2 : a2.toNat < 2 ^ 27) (hb2 : b2.toNat < 2 ^ 27) (ha3 : a3.toNat < 2 ^ 27) (hb3 : b3.toNat < 2 ^ 27) (ha4 : a4.toNat < 2 ^ 27) (hb4 : b4.toNat < 2 ^ 27) (ha5 : a5.toNat < 2 ^ 27) (hb5 : b5.toNat < 2 ^ 27) :
    (cols a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5).Ok ∧
    (cols a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5).n = (a0.toNat + 2 ^ 27 * a1.toNat + 2 ^ 54 * a2.toNat + 2 ^ 81 * a3.toNat + 2 ^ 108 * a4.toNat + 2 ^ 135 * a5.toNat) * (b0.toNat + 2 ^ 27 * b1.toNat + 2 ^ 54 * b2.toNat + 2 ^ 81 * b3.toNat + 2 ^ 108 * b4.toNat + 2 ^ 135 * b5.toNat) := by
  have key : (a0.toNat + 2 ^ 27 * a1.toNat + 2 ^ 54 * a2.toNat + 2 ^ 81 * a3.toNat + 2 ^ 108 * a4.toNat + 2 ^ 135 * a5.toNat) * (b0.toNat + 2 ^ 27 * b1.toNat + 2 ^ 54 * b2.toNat + 2 ^ 81 * b3.toNat + 2 ^ 108 * b4.toNat + 2 ^ 135 * b5.toNat) =
      (a0.toNat * b0.toNat) +
      2 ^ 27 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
      2 ^ 54 * (a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
      2 ^ 81 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat) +
      2 ^ 108 * (a0.toNat * b4.toNat + a1.toNat * b3.toNat + a2.toNat * b2.toNat + a3.toNat * b1.toNat + a4.toNat * b0.toNat) +
      2 ^ 135 * (a0.toNat * b5.toNat + a1.toNat * b4.toNat + a2.toNat * b3.toNat + a3.toNat * b2.toNat + a4.toNat * b1.toNat + a5.toNat * b0.toNat) +
      2 ^ 162 * (a1.toNat * b5.toNat + a2.toNat * b4.toNat + a3.toNat * b3.toNat + a4.toNat * b2.toNat + a5.toNat * b1.toNat) +
      2 ^ 189 * (a2.toNat * b5.toNat + a3.toNat * b4.toNat + a4.toNat * b3.toNat + a5.toNat * b2.toNat) +
      2 ^ 216 * (a3.toNat * b5.toNat + a4.toNat * b4.toNat + a5.toNat * b3.toNat) +
      2 ^ 243 * (a4.toNat * b5.toNat + a5.toNat * b4.toNat) +
      2 ^ 270 * (a5.toNat * b5.toNat) := by
    generalize a0.toNat = x0, b0.toNat = y0, a1.toNat = x1, b1.toNat = y1, a2.toNat = x2, b2.toNat = y2, a3.toNat = x3, b3.toNat = y3, a4.toNat = x4, b4.toNat = y4, a5.toNat = x5, b5.toNat = y5
    grind
  have s0 := accE (by decide) (acc1 (mul_n ha0 hb0))
  have s1 := accE (by decide) (acc (by decide) (acc1 (mul_n ha0 hb1)) (mul_n ha1 hb0))
  have s2 := accE (by decide) (acc (by decide) (acc (by decide) (acc1 (mul_n ha0 hb2)) (mul_n ha1 hb1)) (mul_n ha2 hb0))
  have s3 := accE (by decide) (acc (by decide) (acc (by decide) (acc (by decide) (acc1 (mul_n ha0 hb3)) (mul_n ha1 hb2)) (mul_n ha2 hb1)) (mul_n ha3 hb0))
  have s4 := accE (by decide) (acc (by decide) (acc (by decide) (acc (by decide) (acc (by decide) (acc1 (mul_n ha0 hb4)) (mul_n ha1 hb3)) (mul_n ha2 hb2)) (mul_n ha3 hb1)) (mul_n ha4 hb0))
  have s5 := accE (by decide) (acc (by decide) (acc (by decide) (acc (by decide) (acc (by decide) (acc (by decide) (acc1 (mul_n ha0 hb5)) (mul_n ha1 hb4)) (mul_n ha2 hb3)) (mul_n ha3 hb2)) (mul_n ha4 hb1)) (mul_n ha5 hb0))
  have s6 := accE (by decide) (acc (by decide) (acc (by decide) (acc (by decide) (acc (by decide) (acc1 (mul_n ha1 hb5)) (mul_n ha2 hb4)) (mul_n ha3 hb3)) (mul_n ha4 hb2)) (mul_n ha5 hb1))
  have s7 := accE (by decide) (acc (by decide) (acc (by decide) (acc (by decide) (acc1 (mul_n ha2 hb5)) (mul_n ha3 hb4)) (mul_n ha4 hb3)) (mul_n ha5 hb2))
  have s8 := accE (by decide) (acc (by decide) (acc (by decide) (acc1 (mul_n ha3 hb5)) (mul_n ha4 hb4)) (mul_n ha5 hb3))
  have s9 := accE (by decide) (acc (by decide) (acc1 (mul_n ha4 hb5)) (mul_n ha5 hb4))
  have s10 := accE (by decide) (acc1 (mul_n ha5 hb5))
  refine ⟨⟨s0.2, s1.2, s2.2, s3.2, s4.2, s5.2, s6.2, s7.2, s8.2, s9.2, s10.2⟩, ?_⟩
  rw [key]
  simp only [cols, C11.n, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, s8.1, s9.1, s10.1]

/-- Six limbs and a word g of weight 2 ^ 162. -/
structure C7 where
  (r0 r1 r2 r3 r4 r5 g : UInt64)
def C7.n (c : C7) : Nat := c.r0.toNat + 2 ^ 27 * c.r1.toNat + 2 ^ 54 * c.r2.toNat + 2 ^ 81 * c.r3.toNat + 2 ^ 108 * c.r4.toNat + 2 ^ 135 * c.r5.toNat + 2 ^ 162 * c.g.toNat
/-- The columns from 2 ^ 162 up, carried, times 2 ^ 162 mod p = 134217724 + 2 ^ 27 2687, added to the low ones with carries. -/
@[inline] def fold1 (c : C11) : C7 :=
  let s7 := c.t7 + hi27 c.t6
  let s8 := c.t8 + hi27 s7
  let s9 := c.t9 + hi27 s8
  let s10 := c.t10 + hi27 s9
  let u0 := c.t0 + lo27 c.t6 * 134217724
  let u1 := c.t1 + lo27 s7 * 134217724 + lo27 c.t6 * 2687 + hi27 u0
  let u2 := c.t2 + lo27 s8 * 134217724 + lo27 s7 * 2687 + hi27 u1
  let u3 := c.t3 + lo27 s9 * 134217724 + lo27 s8 * 2687 + hi27 u2
  let u4 := c.t4 + lo27 s10 * 134217724 + lo27 s9 * 2687 + hi27 u3
  let u5 := c.t5 + hi27 s10 * 134217724 + lo27 s10 * 2687 + hi27 u4
  ⟨lo27 u0, lo27 u1, lo27 u2, lo27 u3, lo27 u4, lo27 u5, hi27 s10 * 2687 + hi27 u5⟩
theorem stepS (t s : UInt64) (ht : t.toNat < 2 ^ 57) (hs : s.toNat < 2 ^ 58) :
    (t + hi27 s).toNat < 2 ^ 58 ∧ (t + hi27 s).toNat = t.toNat + (hi27 s).toNat := by
  have := add_n (a := t) rfl (hi27_n s) (by omega); rw [hi27_n]; omega
theorem stepU (t x y u : UInt64) (ht : t.toNat < 2 ^ 57) (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 27) (hu : u.toNat < 2 ^ 59) :
    (t + x * 134217724 + y * 2687 + hi27 u).toNat < 2 ^ 59 ∧
    (t + x * 134217724 + y * 2687 + hi27 u).toNat = t.toNat + x.toNat * 134217724 + y.toNat * 2687 + (hi27 u).toNat := by
  have h := hi27_n u
  have := add_n (add_n (add_n (a := t) rfl (mulc x 134217724 134217724 rfl (by omega)) (by omega))
    (mulc y 2687 2687 rfl (by omega)) (by omega)) (b := hi27 u) rfl (by omega)
  omega
theorem stepU0 (t x : UInt64) (ht : t.toNat < 2 ^ 57) (hx : x.toNat < 2 ^ 27) :
    (t + x * 134217724).toNat < 2 ^ 59 ∧ (t + x * 134217724).toNat = t.toNat + x.toNat * 134217724 := by
  have := add_n (a := t) rfl (mulc x 134217724 134217724 rfl (by omega)) (by omega)
  omega
theorem hiB (s : UInt64) (h : s.toNat < 2 ^ 58) : (hi27 s).toNat < 2 ^ 31 := by rw [hi27_n]; omega
theorem stepG (x u : UInt64) (hx : x.toNat < 2 ^ 31) (hu : u.toNat < 2 ^ 59) :
    (x * 2687 + hi27 u).toNat < 2 ^ 44 ∧ (x * 2687 + hi27 u).toNat = x.toNat * 2687 + (hi27 u).toNat := by
  have h := hi27_n u
  have := add_n (mulc x 2687 2687 rfl (by omega)) (b := hi27 u) rfl (by omega)
  omega
theorem fold1_lin {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 s7 s8 s9 s10 u0 u1 u2 u3 u4 u5 l6 l7 l8 l9 l10 h6 h7 h8 h9 h10 r0 r1 r2 r3 r4 r5 q0 q1 q2 q3 q4 q5 : Nat}
    (e7 : s7 = t7 + h6) (e8 : s8 = t8 + h7) (e9 : s9 = t9 + h8) (e10 : s10 = t10 + h9)
    (f0 : u0 = t0 + l6 * 134217724) (f1 : u1 = t1 + l7 * 134217724 + l6 * 2687 + q0)
    (f2 : u2 = t2 + l8 * 134217724 + l7 * 2687 + q1) (f3 : u3 = t3 + l9 * 134217724 + l8 * 2687 + q2)
    (f4 : u4 = t4 + l10 * 134217724 + l9 * 2687 + q3) (f5 : u5 = t5 + h10 * 134217724 + l10 * 2687 + q4)
    (a6 : t6 = l6 + 2 ^ 27 * h6) (a7 : s7 = l7 + 2 ^ 27 * h7) (a8 : s8 = l8 + 2 ^ 27 * h8) (a9 : s9 = l9 + 2 ^ 27 * h9)
    (a10 : s10 = l10 + 2 ^ 27 * h10) (c0 : u0 = r0 + 2 ^ 27 * q0) (c1 : u1 = r1 + 2 ^ 27 * q1) (c2 : u2 = r2 + 2 ^ 27 * q2) (c3 : u3 = r3 + 2 ^ 27 * q3) (c4 : u4 = r4 + 2 ^ 27 * q4) (c5 : u5 = r5 + 2 ^ 27 * q5) :
    t0 + 2 ^ 27 * t1 + 2 ^ 54 * t2 + 2 ^ 81 * t3 + 2 ^ 108 * t4 + 2 ^ 135 * t5 + 2 ^ 162 * t6 + 2 ^ 189 * t7 + 2 ^ 216 * t8 + 2 ^ 243 * t9 + 2 ^ 270 * t10 =
      r0 + 2 ^ 27 * r1 + 2 ^ 54 * r2 + 2 ^ 81 * r3 + 2 ^ 108 * r4 + 2 ^ 135 * r5 + 2 ^ 162 * (h10 * 2687 + q5) +
      1461501637330902918203684832716283019565738229761 * (4 * (t6 + 2 ^ 27 * t7 + 2 ^ 54 * t8 + 2 ^ 81 * t9 + 2 ^ 108 * t10)) := by
  omega
theorem fold1_ok {c : C11} (h : c.Ok) :
    (fold1 c).r0.toNat < 2 ^ 27 ∧ (fold1 c).r1.toNat < 2 ^ 27 ∧ (fold1 c).r2.toNat < 2 ^ 27 ∧ (fold1 c).r3.toNat < 2 ^ 27 ∧ (fold1 c).r4.toNat < 2 ^ 27 ∧ (fold1 c).r5.toNat < 2 ^ 27 ∧ (fold1 c).g.toNat < 2 ^ 44 ∧
    ∃ k, c.n = (fold1 c).n + p * k := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := c
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have l (x : UInt64) : (lo27 x).toNat < 2 ^ 27 := by rw [lo27_n]; omega
  have l' (x : UInt64) : (lo27 x).toNat < 2 ^ 31 := by rw [lo27_n]; omega
  simp only [fold1, C7.n, C11.n]
  obtain ⟨b7, e7⟩ := stepS t7 t6 h7 (by omega)
  generalize t7 + hi27 t6 = s7 at *
  obtain ⟨b8, e8⟩ := stepS t8 s7 h8 b7
  generalize t8 + hi27 s7 = s8 at *
  obtain ⟨b9, e9⟩ := stepS t9 s8 h9 b8
  generalize t9 + hi27 s8 = s9 at *
  obtain ⟨b10, e10⟩ := stepS t10 s9 h10 b9
  generalize t10 + hi27 s9 = s10 at *
  obtain ⟨g0, f0⟩ := stepU0 t0 (lo27 t6) h0 (l _)
  generalize t0 + lo27 t6 * 134217724 = u0 at *
  obtain ⟨g1, f1⟩ := stepU t1 (lo27 s7) (lo27 t6) u0 h1 (l' _) (l _) g0
  generalize t1 + lo27 s7 * 134217724 + lo27 t6 * 2687 + hi27 u0 = u1 at *
  obtain ⟨g2, f2⟩ := stepU t2 (lo27 s8) (lo27 s7) u1 h2 (l' _) (l _) g1
  generalize t2 + lo27 s8 * 134217724 + lo27 s7 * 2687 + hi27 u1 = u2 at *
  obtain ⟨g3, f3⟩ := stepU t3 (lo27 s9) (lo27 s8) u2 h3 (l' _) (l _) g2
  generalize t3 + lo27 s9 * 134217724 + lo27 s8 * 2687 + hi27 u2 = u3 at *
  obtain ⟨g4, f4⟩ := stepU t4 (lo27 s10) (lo27 s9) u3 h4 (l' _) (l _) g3
  generalize t4 + lo27 s10 * 134217724 + lo27 s9 * 2687 + hi27 u3 = u4 at *
  have b11 := hiB s10 b10
  obtain ⟨g5, f5⟩ := stepU t5 (hi27 s10) (lo27 s10) u4 h5 b11 (l _) g4
  generalize t5 + hi27 s10 * 134217724 + lo27 s10 * 2687 + hi27 u4 = u5 at *
  obtain ⟨g6, f6⟩ := stepG (hi27 s10) u5 b11 g5
  refine ⟨l _, l _, l _, l _, l _, l _, g6,
    4 * (t6.toNat + 2 ^ 27 * t7.toNat + 2 ^ 54 * t8.toNat + 2 ^ 81 * t9.toNat + 2 ^ 108 * t10.toNat), ?_⟩
  rw [f6, p_lit]
  exact fold1_lin e7 e8 e9 e10 f0 f1 f2 f3 f4 f5 (sp27 t6) (sp27 s7) (sp27 s8) (sp27 s9) (sp27 s10)
    (sp27 u0) (sp27 u1) (sp27 u2) (sp27 u3) (sp27 u4) (sp27 u5)

/-- The bits from 2 ^ 160 up times 2 ^ 160 mod p = 90194313215, added to the rest in three words. -/
@[inline] def fold2 (c : C7) : W3 :=
  let t := hi25 c.r5 + c.g * 4
  let y := hi27 t * 90194313215
  ⟨c.r0 + (c.r1 + lo27 y) * 134217728 + lo27 t * 90194313215, c.r2 + c.r3 * 134217728 + hi27 y, c.r4 + lo25 c.r5 * 134217728⟩
theorem fold2_ok {c : C7} (h0 : c.r0.toNat < 2 ^ 27) (h1 : c.r1.toNat < 2 ^ 27) (h2 : c.r2.toNat < 2 ^ 27) (h3 : c.r3.toNat < 2 ^ 27) (h4 : c.r4.toNat < 2 ^ 27) (h5 : c.r5.toNat < 2 ^ 27) (hg : c.g.toNat < 2 ^ 44) :
    (fold2 c).Ok ∧ ∃ k, c.n = (fold2 c).n + p * k := by
  obtain ⟨r0, r1, r2, r3, r4, r5, g⟩ := c
  simp only at h0 h1 h2 h3 h4 h5 hg
  simp only [fold2, W3.Ok, W3.n, C7.n]
  have et : (hi25 r5 + g * 4).toNat = r5.toNat / 2 ^ 25 + g.toNat * 4 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, hi25_n]; omega
  generalize hi25 r5 + g * 4 = t at *
  have ey : (hi27 t * 90194313215).toNat = t.toNat / 2 ^ 27 * 90194313215 := by
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, hi27_n]; omega
  generalize hi27 t * 90194313215 = y at *
  have e0 : (r0 + (r1 + lo27 y) * 134217728 + lo27 t * 90194313215).toNat =
      r0.toNat + (r1.toNat + y.toNat % 2 ^ 27) * 134217728 + t.toNat % 2 ^ 27 * 90194313215 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, lo27_n]; omega
  have e1 : (r2 + r3 * 134217728 + hi27 y).toNat = r2.toNat + r3.toNat * 134217728 + y.toNat / 2 ^ 27 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, hi27_n]; omega
  have e2 : (r4 + lo25 r5 * 134217728).toNat = r4.toNat + r5.toNat % 2 ^ 25 * 134217728 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, lo25_n]; omega
  rw [e0, e1, e2, p_lit]
  refine ⟨⟨by omega, by omega⟩, t.toNat, by omega⟩

/-- The words of a product, below 2 p. -/
@[inline] def mulW (a b : F) : W3 :=
  fold2 (fold1 (cols (lo27 a.w0) (hi27 a.w0) (lo27 a.w1) (hi27 a.w1) (lo27 a.w2) (hi27 a.w2)
    (lo27 b.w0) (hi27 b.w0) (lo27 b.w1) (hi27 b.w1) (lo27 b.w2) (hi27 b.w2)))
theorem limbs (a : F) : (hi27 a.w0).toNat < 2 ^ 27 ∧ (hi27 a.w1).toNat < 2 ^ 27 ∧ (hi27 a.w2).toNat < 2 ^ 27 ∧
    (lo27 a.w0).toNat + 2 ^ 27 * (hi27 a.w0).toNat + 2 ^ 54 * (lo27 a.w1).toNat + 2 ^ 81 * (hi27 a.w1).toNat +
      2 ^ 108 * (lo27 a.w2).toNat + 2 ^ 135 * (hi27 a.w2).toNat = a.val := by
  have ha := a.ok
  rw [p_lit] at ha
  simp only [lo27_n, hi27_n, val]
  omega
theorem mulW_ok (a b : F) : (mulW a b).Ok ∧ (mulW a b).n % p = a.val * b.val % p := by
  have l (x : UInt64) : (lo27 x).toNat < 2 ^ 27 := by rw [lo27_n]; omega
  obtain ⟨a1, a3, a5, ea⟩ := limbs a
  obtain ⟨b1, b3, b5, eb⟩ := limbs b
  obtain ⟨c1, c2⟩ := cols_ok (l a.w0) (l b.w0) a1 b1 (l a.w1) (l b.w1) a3 b3 (l a.w2) (l b.w2) a5 b5
  rw [ea, eb] at c2
  obtain ⟨r0, r1, r2, r3, r4, r5, rg, k1, e1⟩ := fold1_ok c1
  obtain ⟨o, k2, e2⟩ := fold2_ok r0 r1 r2 r3 r4 r5 rg
  refine ⟨o, ?_⟩
  rw [← c2, e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  rfl
/-- Multiplication on the words. -/
def mul.fast (a b : F) : F := red (mulW a b) (mulW_ok a b).1

/-- 2 ^ 54, made once. -/
def m54 : Nat := 18014398509481984
/-- The number of a word, with no big number for a small word. -/
def val.fast (a : F) : Nat :=
  if a.w1 = 0 ∧ a.w2 = 0 then a.w0.toNat else a.w0.toNat + m54 * (a.w1.toNat + m54 * a.w2.toNat)
@[csimp] theorem val_eq_fast : @val = @val.fast := by
  funext a
  simp only [val, val.fast, m54]
  split
  · rename_i h; simp [h.1, h.2]
  · omega

theorem ofLt_ok (n : Nat) (h : n < p) : (lo54 n.toUInt64).toNat = n % 2 ^ 54 ∧ (lo54 (n >>> 54).toUInt64).toNat = n / 2 ^ 54 % 2 ^ 54 ∧
    (n >>> 108).toUInt64.toNat = n / 2 ^ 108 := by
  rw [p_lit] at h
  simp only [lo54_n, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega
/-- ofLt by shifts. -/
def ofLt.fast (n : Nat) (h : n < p) : F :=
  ⟨lo54 n.toUInt64, lo54 (n >>> 54).toUInt64, (n >>> 108).toUInt64, by
    obtain ⟨a, b, c⟩ := ofLt_ok n h
    rw [a, b, c]; omega⟩
@[csimp] theorem ofLt_eq_fast : @ofLt = @ofLt.fast := by
  funext n h
  apply ext
  obtain ⟨a, b, c⟩ := ofLt_ok n h
  rw [val_ofLt]
  simp only [val, ofLt.fast, a, b, c]
  omega

/-- The residue of a number, with no division for one below p. -/
def ofNat.fast (n : Nat) : F :=
  if h : n < p then ofLt n h else ofLt (n % p) (Nat.mod_lt _ p_pos)
@[csimp] theorem ofNat_eq_fast : @ofNat = @ofNat.fast := by
  funext n
  apply ext
  simp only [ofNat.fast]
  split
  · rename_i h
    rw [val_ofNat, val_ofLt, Nat.mod_eq_of_lt h]
  · rw [val_ofNat, val_ofLt]

@[csimp] theorem add_eq_fast : @add = @add.fast := by
  funext a b; apply ext; rw [add.fast, red_val, (addW_ok a b).2, val_ops.1]
@[csimp] theorem sub_eq_fast : @sub = @sub.fast := by
  funext a b; apply ext; rw [sub.fast, red_val, (subW_ok a b).2, val_ops.2.2.1]
@[csimp] theorem mul_eq_fast : @mul = @mul.fast := by
  funext a b; apply ext; rw [mul.fast, red_val, (mulW_ok a b).2, val_ops.2.1]
/-- Negation as 0 - a. -/
def neg.fast (a : F) : F := sub (ofNat 0) a
@[csimp] theorem neg_eq_fast : @neg = @neg.fast := by
  funext a; apply ext; rw [neg.fast, val_ops.2.2.2, val_ops.2.2.1, val_ofNat, Nat.zero_mod, Nat.add_zero]
end F

/-! ## Bytes -/

/-- The eight bytes of a word in front of a list. -/
@[inline] def le8 (w : UInt64) (t : Bytes) : Bytes :=
  w.toUInt8 :: (w >>> 8).toUInt8 :: (w >>> 16).toUInt8 :: (w >>> 24).toUInt8 ::
    (w >>> 32).toUInt8 :: (w >>> 40).toUInt8 :: (w >>> 48).toUInt8 :: (w >>> 56).toUInt8 :: t

theorem le_succ' (k n : Nat) : le (k + 1) n = n.toUInt8 :: le k (n >>> 8) := by
  simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.shiftRight_add, Nat.mul_add, Nat.add_comm]
theorem byte' (n s : Nat) (hs : s + 8 ≤ 64) : (n >>> s).toUInt8 = (n.toUInt64 >>> s.toUInt64).toUInt8 := by
  apply UInt8.toNat_inj.1
  have h64 : s % 64 = s := Nat.mod_eq_of_lt (by omega)
  simp [h64]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have e : (18446744073709551616 : Nat) = 2 ^ s * 2 ^ (64 - s) := by
    rw [← Nat.pow_add]; simp [show s + (64 - s) = 64 by omega]
  rw [e, Nat.mod_mul_right_div_self]
  have d : 256 ∣ 2 ^ (64 - s) := by
    exact Nat.pow_dvd_pow 2 (show 8 ≤ 64 - s by omega)
  rw [Nat.mod_mod_of_dvd _ d]
theorem le_add8 (k n : Nat) : le (k + 8) n = le8 n.toUInt64 (le k (n >>> 64)) := by
  have e0 : n.toUInt8 = n.toUInt64.toUInt8 := by simp
  have e8 : (n >>> 8).toUInt8 = (n.toUInt64 >>> 8).toUInt8 := byte' n 8 (by omega)
  have e16 : (n >>> 16).toUInt8 = (n.toUInt64 >>> 16).toUInt8 := byte' n 16 (by omega)
  have e24 : (n >>> 24).toUInt8 = (n.toUInt64 >>> 24).toUInt8 := byte' n 24 (by omega)
  have e32 : (n >>> 32).toUInt8 = (n.toUInt64 >>> 32).toUInt8 := byte' n 32 (by omega)
  have e40 : (n >>> 40).toUInt8 = (n.toUInt64 >>> 40).toUInt8 := byte' n 40 (by omega)
  have e48 : (n >>> 48).toUInt8 = (n.toUInt64 >>> 48).toUInt8 := byte' n 48 (by omega)
  have e56 : (n >>> 56).toUInt8 = (n.toUInt64 >>> 56).toUInt8 := byte' n 56 (by omega)
  simp only [le_succ', le8, ← Nat.shiftRight_add, Nat.reduceAdd, e0, e8, e16, e24, e32, e40, e48, e56]

/-- le by words of eight bytes. -/
def le.fast : Nat → Nat → Bytes
  | k + 8, n => le8 n.toUInt64 (le.fast k (n >>> 64))
  | k, n => le k n

@[csimp] theorem le_eq_fast : @le = @le.fast := by
  funext k n
  induction k, n using le.fast.induct with
  | case1 k n ih => rw [le.fast, le_add8, ih]
  | case2 k n h => rw [le.fast]; simpa using h

/-- ofLE by chunks of seven bytes, which stay small numbers. -/
def ofLE.fast : Bytes → Nat
  | a :: b :: c :: d :: e :: f :: g :: r =>
    (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * (d.toNat + 256 * (e.toNat + 256 * (f.toNat +
      256 * g.toNat)))))) + (ofLE.fast r <<< 56)
  | r => ofLE r

theorem ofLE_cons (a : UInt8) (r : Bytes) : ofLE (a :: r) = a.toNat + 256 * ofLE r := rfl

@[csimp] theorem ofLE_eq_fast : @ofLE = @ofLE.fast := by
  funext l
  induction l using ofLE.fast.induct with
  | case1 a b c d e f g r ih =>
    have e1 : ofLE.fast (a :: b :: c :: d :: e :: f :: g :: r) = (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 *
        (d.toNat + 256 * (e.toNat + 256 * (f.toNat + 256 * g.toNat)))))) + (ofLE.fast r <<< 56) := rfl
    rw [e1]
    simp only [ofLE_cons, ← ih, Nat.shiftLeft_eq]
    omega
  | case2 r h =>
    rw [ofLE.fast.eq_def]
    split
    · exact (h _ _ _ _ _ _ _ _ rfl).elim
    · rfl

end HashCore
