-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Quick/Word.lean: field arithmetic on whole words. mulHi is the schoolbook high half.
-/
import HashCore.Fast.Defs
namespace Quick
open HashCore HashCore.F

set_option exponentiation.threshold 400

/-- The high 64 bits of x y. -/
@[inline] def mulHi (x y : UInt64) : UInt64 :=
  let xl := x &&& 0xFFFFFFFF
  let xh := x >>> 32
  let yl := y &&& 0xFFFFFFFF
  let yh := y >>> 32
  let t := xh * yl + ((xl * yl) >>> 32)
  let w := (t &&& 0xFFFFFFFF) + xl * yh
  xh * yh + (t >>> 32) + (w >>> 32)

theorem lo32_n (t : UInt64) : (t &&& 0xFFFFFFFF).toNat = t.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
theorem hi32_n (t : UInt64) : (t >>> 32).toNat = t.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 32
theorem hi10_n (t : UInt64) : (t >>> 10).toNat = t.toNat / 2 ^ 10 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 10
theorem hi52_n (t : UInt64) : (t >>> 52).toNat = t.toNat / 2 ^ 52 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 52
theorem lo52_n (t : UInt64) : (t &&& 0xFFFFFFFFFFFFF).toNat = t.toNat % 2 ^ 52 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 52

theorem mulHi_n (x y : UInt64) : (mulHi x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have m (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  simp only [mulHi, UInt64.toNat_add, UInt64.toNat_mul, lo32_n, hi32_n]
  have ex : x.toNat = x.toNat % 2 ^ 32 + 2 ^ 32 * (x.toNat / 2 ^ 32) := by omega
  have ey : y.toNat = y.toNat % 2 ^ 32 + 2 ^ 32 * (y.toNat / 2 ^ 32) := by omega
  have bx : x.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have b_y : y.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have cx : x.toNat % 2 ^ 32 < 2 ^ 32 := by omega
  have cy : y.toNat % 2 ^ 32 < 2 ^ 32 := by omega
  generalize x.toNat % 2 ^ 32 = a, x.toNat / 2 ^ 32 = b, y.toNat % 2 ^ 32 = c, y.toNat / 2 ^ 32 = d at *
  have e : x.toNat * y.toNat = a * c + 2 ^ 32 * (b * c) + 2 ^ 32 * (a * d) + 2 ^ 64 * (b * d) := by
    rw [ex, ey]; grind
  have h1 := m a c cx cy
  have h2 := m b c bx cy
  have h3 := m a d cx b_y
  have h4 := m b d bx b_y
  rw [e]
  generalize a * c = p1, b * c = p2, a * d = p3, b * d = p4 at *
  omega

/-- The low 54 bits of a y, for x = 2 ^ 10 a; mulHi x y is the rest. -/
@[inline] def mulLo (x y : UInt64) : UInt64 := (x * y) >>> 10
theorem mul54 {x y : UInt64} {a : Nat} (h : x.toNat = 2 ^ 10 * a) :
    (mulLo x y).toNat = a * y.toNat % 2 ^ 54 ∧ (mulHi x y).toNat = a * y.toNat / 2 ^ 54 := by
  rw [mulLo, hi10_n, UInt64.toNat_mul, mulHi_n, h, Nat.mul_assoc]
  generalize a * y.toNat = z
  omega

/-- 2 ^ 54 - 1. -/
@[noinline] def kM : UInt64 := 0x3FFFFFFFFFFFFF
/-- 2 ^ 10 (2 ^ 162 mod p). -/
@[noinline, never_extract] def kK : UInt64 := 369435906928640
/-- 2 ^ 10 (2 ^ 160 mod p). -/
@[noinline, never_extract] def kC : UInt64 := 92358976732160

/-- a for t = 0 and b for t = 1, with no branch: so a chain of inline operations makes no object. -/
@[inline] def pick (t a b : UInt64) : UInt64 := a ^^^ ((a ^^^ b) &&& (0 - t))
theorem pick0 (a b : UInt64) : pick 0 a b = a := by simp [pick]
theorem pick1 (a b : UInt64) : pick 1 a b = b := by
  rw [pick, show (0 - 1 : UInt64) = -1 from rfl, UInt64.and_neg_one, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

/-- redW with no branch. -/
@[inline] def sel3 (x0 x1 x2 : UInt64) : W3 :=
  let y1 := x1 + hi54 x0
  let c0 := x0 &&& kM
  let c1 := y1 &&& kM
  let c2 := x2 + hi54 y1
  let d0 := c0 + 90194313215
  let d1 := c1 + hi54 d0
  let d2 := c2 + hi54 d1
  let t := d2 >>> 52
  ⟨pick t c0 (d0 &&& kM), pick t c1 (d1 &&& kM), pick t c2 (d2 - 4503599627370496)⟩

theorem sel3_ok {x0 x1 x2 : UInt64} (h : (⟨x0, x1, x2⟩ : W3).Ok) :
    (sel3 x0 x1 x2).x0.toNat < 2 ^ 54 ∧ (sel3 x0 x1 x2).x1.toNat < 2 ^ 54 ∧ (sel3 x0 x1 x2).n = W3.n ⟨x0, x1, x2⟩ % p := by
  have r := redW_ok h
  have l := Nat.mod_lt (W3.n ⟨x0, x1, x2⟩) p_pos
  generalize W3.n ⟨x0, x1, x2⟩ % p = v at r l ⊢
  simp only [redW, car, lo54] at r
  simp only [sel3, kM]
  generalize x2 + hi54 (x1 + hi54 x0) + hi54 ((x1 + hi54 x0 &&& 18014398509481983) + hi54 ((x0 &&& 18014398509481983) + 90194313215)) = d at r ⊢
  have e := hi52_n d
  split at r
  · rename_i g
    have g' : d.toNat < 4503599627370496 := UInt64.lt_iff_toNat_lt.1 g
    have : d >>> 52 = 0 := UInt64.toNat_inj.1 (by rw [e]; show _ = 0; omega)
    simpa only [this, pick0] using r
  · rename_i g
    have g' : ¬ d.toNat < 4503599627370496 := fun k => g (UInt64.lt_iff_toNat_lt.2 k)
    have s : (d - 4503599627370496).toNat = d.toNat - 4503599627370496 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show 4503599627370496 ≤ _; omega))
    have q := r.2.2
    simp only [W3.n, s] at q
    rw [p_lit] at l
    have : d >>> 52 = 1 := UInt64.toNat_inj.1 (by rw [e]; show _ = 1; omega)
    simpa only [this, pick1] using r

/-- mkW by cases. -/
@[inline] def mk3 (r : W3) (h : r.x0.toNat < 2 ^ 54 ∧ r.x1.toNat < 2 ^ 54 ∧ r.n < p) : F :=
  match r, h with | ⟨a, b, c⟩, h => ⟨a, b, c, h⟩

/-- The field word of three words below 2 p. -/
@[inline] def fin3 (x0 x1 x2 : UInt64) (h : (⟨x0, x1, x2⟩ : W3).Ok) : F :=
  mk3 (sel3 x0 x1 x2) ⟨(sel3_ok h).1, (sel3_ok h).2.1, Nat.lt_of_le_of_lt (Nat.le_of_eq (sel3_ok h).2.2) (Nat.mod_lt _ p_pos)⟩

unseal F.val in
theorem val_def (a : F) : a.val = a.w0.toNat + 2 ^ 54 * a.w1.toNat + 2 ^ 108 * a.w2.toNat := rfl

theorem fin3_val (x0 x1 x2 : UInt64) (h) : (fin3 x0 x1 x2 h).val = (x0.toNat + 2 ^ 54 * x1.toNat + 2 ^ 108 * x2.toNat) % p :=
  (val_def _).trans (sel3_ok h).2.2

/-- fin3 with a short way for a number well below p: for the last operation before an object is made. -/
@[inline] def finJ (x0 x1 x2 : UInt64) (h : (⟨x0, x1, x2⟩ : W3).Ok) : F :=
  let y1 := x1 + hi54 x0
  let y2 := x2 + hi54 y1
  if g : y2 < 4503599627370495 then ⟨lo54 x0, lo54 y1, y2, by
    have g' : y2.toNat < 4503599627370495 := UInt64.lt_iff_toNat_lt.1 g
    rw [lo54_n, lo54_n, p_lit]; omega⟩
  else fin3 x0 x1 x2 h
theorem finJ_eq (x0 x1 x2 : UInt64) (h) : finJ x0 x1 x2 h = fin3 x0 x1 x2 h := by
  simp only [finJ]
  split
  · apply F.ext
    have c := (car_ok (x := ⟨x0, x1, x2⟩) h.1 (by have := h.2; rw [p_lit] at this; omega)).2.2
    simp only [car, W3.n] at c
    rw [fin3_val, ← c, ← Nat.mod_eq_of_lt (F.isLt _), val_def]
  · rfl

/-- A sum of products that is not yet reduced: any six words, standing for c0 + 2 ^ 54 c1 + .. + 2 ^ 270 c5. -/
structure Acc where
  (c0 c1 c2 c3 c4 c5 : UInt64)
  deriving Inhabited

namespace Acc
/-- The number. -/
def n (s : Acc) : Nat := s.c0.toNat + 2 ^ 54 * s.c1.toNat + 2 ^ 108 * s.c2.toNat + 2 ^ 162 * s.c3.toNat + 2 ^ 216 * s.c4.toNat + 2 ^ 270 * s.c5.toNat
/-- Every word is below 2 ^ 62. -/
def Sm (s : Acc) : Prop := s.c0.toNat < 2 ^ 62 ∧ s.c1.toNat < 2 ^ 62 ∧ s.c2.toNat < 2 ^ 62 ∧ s.c3.toNat < 2 ^ 62 ∧ s.c4.toNat < 2 ^ 62 ∧ s.c5.toNat < 2 ^ 62

/-- The same residue with room in every word. -/
@[inline] def room (s : Acc) : Acc :=
  match s with
  | ⟨c0, c1, c2, c3, c4, c5⟩ =>
    if c0 ||| c1 ||| c2 ||| c3 ||| c4 ||| c5 < 4611686018427387904 then ⟨c0, c1, c2, c3, c4, c5⟩ else
    ⟨lo54 c0, lo54 c1 + hi54 c0, lo54 c2 + hi54 c1, lo54 c3 + hi54 c2 + hi54 c5 * 360777252860, lo54 c4 + hi54 c3, lo54 c5 + hi54 c4⟩

theorem room_ok (s : Acc) : s.room.Sm ∧ s.room.n % p = s.n % p := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := s
  simp only [room]
  split
  · rename_i g
    have g' : (c0 ||| c1 ||| c2 ||| c3 ||| c4 ||| c5).toNat < 4611686018427387904 := UInt64.lt_iff_toNat_lt.1 g
    simp only [UInt64.toNat_or] at g'
    have l (a b : Nat) : a ≤ a ||| b := Nat.left_le_or
    have r (a b : Nat) : b ≤ a ||| b := Nat.right_le_or
    have := l c0.toNat c1.toNat; have := r c0.toNat c1.toNat
    generalize c0.toNat ||| c1.toNat = o1 at *
    have := l o1 c2.toNat; have := r o1 c2.toNat
    generalize o1 ||| c2.toNat = o2 at *
    have := l o2 c3.toNat; have := r o2 c3.toNat
    generalize o2 ||| c3.toNat = o3 at *
    have := l o3 c4.toNat; have := r o3 c4.toNat
    generalize o3 ||| c4.toNat = o4 at *
    have := l o4 c5.toNat; have := r o4 c5.toNat
    exact ⟨by simp only [Sm]; omega, rfl⟩
  · have b (x y : UInt64) : (lo54 x + hi54 y).toNat = x.toNat % 2 ^ 54 + y.toNat / 2 ^ 54 :=
      add_n (lo54_n x) (hi54_n y) (by have := y.toNat_lt; omega)
    have := c0.toNat_lt; have := c1.toNat_lt; have := c2.toNat_lt; have := c3.toNat_lt; have := c4.toNat_lt; have := c5.toNat_lt
    have e5 := mulc (hi54 c5) 360777252860 360777252860 rfl (by rw [hi54_n]; omega)
    rw [hi54_n] at e5
    have e3 := add_n (b c3 c2) e5 (by omega)
    refine ⟨by simp only [Sm, e3, b, lo54_n]; omega, ?_⟩
    rw [← Nat.add_mul_mod_self_left _ p (2 ^ 164 * (c5.toNat / 2 ^ 54))]
    congr 1
    simp only [n, e3, b, lo54_n, p_lit]
    omega

theorem red_ok {c0 c1 c2 c3 c4 c5 : UInt64} (h : Sm ⟨c0, c1, c2, c3, c4, c5⟩) :
    let d2 := c2 + mulHi kK c4 + mulLo kK c5
    let t := (d2 >>> 52) + mulHi kK c5 * 4
    let x : W3 := ⟨c0 + mulLo kK c3 + mulLo kC t, c1 + mulHi kK c3 + mulLo kK c4 + mulHi kC t, d2 &&& 0xFFFFFFFFFFFFF⟩
    x.Ok ∧ x.n % p = n ⟨c0, c1, c2, c3, c4, c5⟩ % p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  simp only at h0 h1 h2 h3 h4 h5
  have k (y : UInt64) := mul54 (x := kK) (y := y) (a := 360777252860) rfl
  intro d2 t x
  have e2 : d2.toNat = _ := add_n (add_n (a := c2) rfl (k c4).2 (by omega)) (k c5).1 (by omega)
  have e4 := mulc (mulHi kK c5) 4 4 rfl (by rw [(k c5).2]; omega)
  rw [(k c5).2] at e4
  have et : t.toNat = _ := add_n (hi52_n d2) e4 (by omega)
  have kt := mul54 (x := kC) (y := t) (a := 90194313215) rfl
  have e0 := add_n (add_n (a := c0) rfl (k c3).1 (by omega)) kt.1 (by omega)
  have e1 := add_n (add_n (add_n (a := c1) rfl (k c3).2 (by omega)) (k c4).1 (by omega)) kt.2 (by omega)
  have e2' := lo52_n d2
  refine ⟨by simp only [x, W3.Ok, W3.n, e0, e1, e2', p_lit]; omega, ?_⟩
  rw [← Nat.add_mul_mod_self_left _ p (t.toNat + 4 * (c3.toNat + 2 ^ 54 * c4.toNat + 2 ^ 108 * c5.toNat))]
  congr 1
  simp only [x, W3.n, n, e0, e1, e2', p_lit]
  omega

/-- The field word of small words. -/
@[inline] def red (s : Acc) (h : s.Sm) : F :=
  match s, h with
  | ⟨c0, c1, c2, c3, c4, c5⟩, h =>
    let d2 := c2 + mulHi kK c4 + mulLo kK c5
    let t := (d2 >>> 52) + mulHi kK c5 * 4
    fin3 (c0 + mulLo kK c3 + mulLo kC t) (c1 + mulHi kK c3 + mulLo kK c4 + mulHi kC t) (d2 &&& 0xFFFFFFFFFFFFF) (red_ok h).1
theorem red_val (s : Acc) (h) : (red s h).val = s.n % p := (fin3_val _ _ _ (red_ok h).1).trans (red_ok h).2

/-- red with finJ. -/
@[inline] def redJ (s : Acc) (h : s.Sm) : F :=
  match s, h with
  | ⟨c0, c1, c2, c3, c4, c5⟩, h =>
    let d2 := c2 + mulHi kK c4 + mulLo kK c5
    let t := (d2 >>> 52) + mulHi kK c5 * 4
    finJ (c0 + mulLo kK c3 + mulLo kC t) (c1 + mulHi kK c3 + mulLo kK c4 + mulHi kC t) (d2 &&& 0xFFFFFFFFFFFFF) (red_ok h).1
theorem redJ_eq (s : Acc) (h) : redJ s h = red s h := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := s
  simp only [redJ, red, finJ_eq]
end Acc

/-- A field word as a sum. -/
@[inline] def Acc.ofF (a : F) : Acc := match a with | ⟨a0, a1, a2, _⟩ => ⟨a0, a1, a2, 0, 0, 0⟩

end Quick
