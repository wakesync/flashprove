-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Mont.lean: numbers modulo an odd q under 2 ^ 126 on two words, each held times 2 ^ 128. -/
import Mathlib
import KL.Word
set_option exponentiation.threshold 400
namespace KL.Word
open Function

structure Modulus where
  (q one square : W) (inv : UInt64)
  ok : q.val < 2 ^ 126 ∧ q.lo * inv + 1 = 0 ∧ one.val = 2 ^ 128 % q.val ∧ square.val = 2 ^ 256 % q.val
deriving DecidableEq
/-- Newton's steps give the inverse of the low word; the check says so. -/
def Modulus.of (n : ℕ) : Option Modulus := let q := ofNat n; let x := 0 - (List.range 6).foldl (fun x _ => x * (2 - q.lo * x)) 1
  if h : q.val < 2 ^ 126 ∧ q.lo * x + 1 = 0 ∧ (ofNat (2 ^ 128 % n)).val = 2 ^ 128 % q.val ∧ (ofNat (2 ^ 256 % n)).val = 2 ^ 256 % q.val then some ⟨q, _, _, x, h⟩ else none
def Mont (c : Modulus) := {a : W // a.val < c.q.val}
namespace Mont
variable (c : Modulus)
theorem odd : c.q.val % 2 = 1 := by
  have := congrArg (·.toNat % 2) c.ok.2.1
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_one, UInt64.toNat_zero] at this
  have h : (c.q.lo.toNat * c.inv.toNat) % 2 = 1 := by omega
  have := Nat.odd_iff.1 (Nat.odd_mul.1 (Nat.odd_iff.2 h)).1; unfold W.val; omega
theorem trim_ok (l h : UInt64) (hn : l.toNat + 2 ^ 64 * h.toNat < 2 * c.q.val) : let d := h - (c.q.hi + less l c.q.lo)
    (pick (d >>> 63) (l - c.q.lo) l).toNat + 2 ^ 64 * (pick (d >>> 63) d h).toNat = (l.toNat + 2 ^ 64 * h.toNat) % c.q.val := by
  intro d
  have a := bw_n l c.q.lo; have b := cy_n c.q.hi (less l c.q.lo); have e := bw_n h (c.q.hi + less l c.q.lo); have := c.ok.1
  have t : (d >>> 63).toNat = d.toNat / 2 ^ 63 := by rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 63
  by_cases g : l.toNat + 2 ^ 64 * h.toNat < c.q.val
  · rw [pick1 (by unfold W.val d at *; omega), pick1 (by unfold W.val d at *; omega), Nat.mod_eq_of_lt g]
  · rw [pick0 (by unfold W.val d at *; omega), pick0 (by unfold W.val d at *; omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; unfold W.val d at *; omega
/-- The element held as a number under 2 q. -/
@[inline] def trim (l h : UInt64) (hn : l.toNat + 2 ^ 64 * h.toNat < 2 * c.q.val) : Mont c := let d := h - (c.q.hi + less l c.q.lo); let t := d >>> 63
  have lt := (trim_ok c l h hn).trans_lt (Nat.mod_lt _ (by omega)); ⟨⟨pick t (l - c.q.lo) l, pick t d h, lt.trans c.q.ok⟩, lt⟩
theorem clears (t : UInt64) : (macL (t * c.inv) c.q.lo t 0).toNat = 0 := by
  rw [macL, UInt64.add_zero, UInt64.mul_assoc, UInt64.mul_comm c.inv, show t * (c.q.lo * c.inv) + t = t * (c.q.lo * c.inv + 1) by rw [UInt64.mul_add, UInt64.mul_one], c.ok.2.1, UInt64.mul_zero]; rfl
/-- The two high words after adding a multiple of q that clears the two low ones. -/
@[inline] def halve {β : Type} (k : UInt64 → UInt64 → β) (t0 t1 t2 t3 : UInt64) : β :=
  let m := t0 * c.inv; let u := macH m c.q.lo t0 0; let s := macL m c.q.hi t1 u; let h := macH m c.q.hi t1 u
  let n := s * c.inv; let v := macH n c.q.lo s 0
  k (macL n c.q.hi (t2 + h) v) (t3 + cy t2 h + macH n c.q.hi (t2 + h) v)
theorem halve_ok {t0 t1 t2 t3} (hn : num t0 t1 t2 t3 0 < 2 ^ 128 * c.q.val) : let x := halve c (·.toNat + 2 ^ 64 * ·.toNat) t0 t1 t2 t3
    x < 2 * c.q.val ∧ ∃ m, 2 ^ 128 * x = num t0 t1 t2 t3 0 + m * c.q.val := by
  simp only [halve]
  have a := mac_n (t0 * c.inv) c.q.lo t0 0; rw [clears] at a
  generalize t0 * c.inv = m, macH _ c.q.lo t0 0 = u at *
  have b := mac_n m c.q.hi t1 u
  generalize macL m c.q.hi t1 u = s, macH m c.q.hi t1 u = h at *
  have d := mac_n (s * c.inv) c.q.lo s 0; rw [clears] at d
  generalize s * c.inv = n, macH _ c.q.lo s 0 = v at *
  have e := mac_n n c.q.hi (t2 + h) v; have f := cy_n t2 h; have := c.ok.1
  have M : (m.toNat + 2 ^ 64 * n.toNat) * c.q.val = m.toNat * c.q.lo.toNat + 2 ^ 64 * (m.toNat * c.q.hi.toNat) + 2 ^ 64 * (n.toNat * c.q.lo.toNat) + 2 ^ 128 * (n.toNat * c.q.hi.toNat) := by unfold W.val; ring
  have := Nat.mul_le_mul_right c.q.val (show m.toNat + 2 ^ 64 * n.toNat ≤ 2 ^ 128 by have := m.toNat_lt; have := n.toNat_lt; omega)
  simp only [num, UInt64.toNat_add _ (macH ..), UInt64.toNat_add t3, UInt64.toNat_zero] at *
  exact ⟨by omega, m.toNat + 2 ^ 64 * n.toNat, by omega⟩
theorem times_ok {a b : W} (h : b.val < c.q.val) : let x := wide a b 0 0 (halve c (·.toNat + 2 ^ 64 * ·.toNat)); x < 2 * c.q.val ∧ ∃ m, 2 ^ 128 * x = a.val * b.val + m * c.q.val := by
  obtain ⟨t0, t1, t2, t3, e, n⟩ := wide_ok a b 0 0 (halve c (·.toNat + 2 ^ 64 * ·.toNat))
  replace n : _ = a.val * b.val := n
  rw [e, ← n]; exact halve_ok c (n ▸ Nat.mul_lt_mul'' (a.val_lt.trans (by norm_num)) h)
/-- a b / 2 ^ 128. -/
@[inline] def times (a b : W) (h : b.val < c.q.val) : Mont c := trim c (wide a b 0 0 (halve c fun x _ => x)) (wide a b 0 0 (halve c fun _ y => y)) (times_ok c h).1
theorem pos : 0 < c.q.val := by have := odd c; omega
@[inline] def ofWord (a : W) : Mont c := times c a c.square (c.ok.2.2.2 ▸ Nat.mod_lt _ (pos c))
variable {c} (a b : Mont c)
theorem add_ok : (a.1.lo + b.1.lo).toNat + 2 ^ 64 * (a.1.hi + b.1.hi + cy a.1.lo b.1.lo).toNat = a.1.val + b.1.val := by
  have := cy_n a.1.lo b.1.lo; have := a.2; have := b.2; have := c.ok.1; simp only [W.val, UInt64.toNat_add _ (cy ..), UInt64.toNat_add a.1.hi] at *; omega
theorem sub_ok : (a.1.lo + c.q.lo - b.1.lo).toNat + 2 ^ 64 * (a.1.hi + c.q.hi + cy a.1.lo c.q.lo - (b.1.hi + less (a.1.lo + c.q.lo) b.1.lo)).toNat + b.1.val = a.1.val + c.q.val := by
  have := cy_n a.1.lo c.q.lo; have := bw_n (a.1.lo + c.q.lo) b.1.lo; have := bw_n (a.1.hi + c.q.hi + cy a.1.lo c.q.lo) (b.1.hi + less (a.1.lo + c.q.lo) b.1.lo)
  have := a.2; have := b.2; have := c.ok.1; simp only [W.val, UInt64.toNat_add _ (cy ..), UInt64.toNat_add a.1.hi, UInt64.toNat_add b.1.hi] at *; omega
@[always_inline] instance : Add (Mont c) := ⟨fun a b => trim c _ _ ((add_ok a b).trans_lt (by have := a.2; have := b.2; omega))⟩
@[always_inline] instance : Sub (Mont c) := ⟨fun a b => trim c (a.1.lo + c.q.lo - b.1.lo) (a.1.hi + c.q.hi + cy a.1.lo c.q.lo - (b.1.hi + less (a.1.lo + c.q.lo) b.1.lo)) (by have := sub_ok a b; have := a.2; omega)⟩
@[always_inline] instance : Mul (Mont c) := ⟨fun a b => times c a.1 b.1 b.2⟩
instance : Zero (Mont c) := ⟨0, pos c⟩
instance : One (Mont c) := ⟨c.one, c.ok.2.2.1 ▸ Nat.mod_lt _ (pos c)⟩
instance : IntCast (Mont c) := ⟨fun z => ofWord c (ofNat (z % c.q.val).toNat)⟩
instance : DecidableEq (Mont c) := inferInstanceAs (DecidableEq (Subtype _))
@[inline] def out : W := (times c 1 a.1 a.2).1

instance : NeZero c.q.val := ⟨(pos c).ne'⟩
def meant : ZMod c.q.val := a.1.val * ((2 ^ 128 : ℕ) : ZMod c.q.val)⁻¹
theorem unit : ((2 ^ 128 : ℕ) : ZMod c.q.val) * ((2 ^ 128 : ℕ) : ZMod c.q.val)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ (.pow_left _ (Nat.coprime_two_left.2 (Nat.odd_iff.2 (odd c))))
theorem trim_val (l h hn) : ((trim c l h hn).1.val : ZMod c.q.val) = (l.toNat + 2 ^ 64 * h.toNat : ℕ) := (congrArg _ (trim_ok c l h hn)).trans (ZMod.natCast_mod ..)
theorem times_val (a b : W) (h) : ((times c a b h).1.val : ZMod c.q.val) = a.val * b.val * ((2 ^ 128 : ℕ) : ZMod c.q.val)⁻¹ := by
  obtain ⟨m, e⟩ := (times_ok c (a := a) h).2
  have e := congrArg (Nat.cast (R := ZMod c.q.val)) e
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at e
  rw [← e, mul_right_comm, unit, one_mul]; exact trim_val ..
theorem meant_inj : Injective (meant (c := c)) := fun a b h => Subtype.ext (W.ext (by
  have := congrArg (ZMod.val <| · * ((2 ^ 128 : ℕ) : ZMod c.q.val)) h
  simpa only [meant, mul_assoc, mul_comm _⁻¹, unit, mul_one, ZMod.val_cast_of_lt a.2, ZMod.val_cast_of_lt b.2] using this))
theorem meant_word (a : W) : (ofWord c a).meant = a.val := by
  rw [meant, ofWord, times_val, c.ok.2.2.2, ZMod.natCast_mod, show 2 ^ 256 = 2 ^ 128 * 2 ^ 128 by norm_num, Nat.cast_mul, mul_assoc, mul_assoc, mul_mul_mul_comm, unit, mul_one, mul_one]
theorem meant_int (z : ℤ) : (z : Mont c).meant = z := by
  have := pos c; have := Int.emod_lt_of_pos z (b := c.q.val) (by omega); have := Int.emod_nonneg z (b := c.q.val) (by omega); have := c.ok.1
  rw [show (z : Mont c) = ofWord c _ from rfl, meant_word, val_ofNat, Nat.mod_eq_of_lt (by omega), ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ZMod.intCast_mod]
theorem meant_add : (a + b).meant = a.meant + b.meant := by rw [meant, meant, meant, ← add_mul, ← Nat.cast_add, ← add_ok]; exact congrArg (· * _) (trim_val ..)
theorem meant_sub : (a - b).meant = a.meant - b.meant := by
  rw [meant, meant, meant, ← sub_mul]; refine congrArg (· * _) ((trim_val ..).trans (eq_sub_of_add_eq ?_))
  rw [← Nat.cast_add, sub_ok, Nat.cast_add, ZMod.natCast_self, add_zero]
theorem meant_mul : (a * b).meant = a.meant * b.meant := (congrArg (· * _) (times_val ..)).trans (by unfold meant; ring)
theorem out_val : a.out.val = a.meant.val := (ZMod.val_cast_of_lt (times c 1 a.1 a.2).2).symm.trans (congrArg _ ((times_val ..).trans (congrArg (· * _) ((congrArg (· * _) Nat.cast_one).trans (one_mul _)))))
def back (z : ZMod c.q.val) : Mont c := (z.val : ℤ)
theorem meant_back (z) : (back z : Mont c).meant = z := by rw [back, meant_int, Int.cast_natCast, ZMod.natCast_zmod_val]
noncomputable instance : CommRing (Mont c) :=
  letI : Neg (Mont c) := ⟨fun a => back (-a.meant)⟩; letI : SMul ℕ (Mont c) := ⟨fun n a => back (n • a.meant)⟩; letI : SMul ℤ (Mont c) := ⟨fun n a => back (n • a.meant)⟩
  letI : Pow (Mont c) ℕ := ⟨fun a n => back (a.meant ^ n)⟩; letI : NatCast (Mont c) := ⟨fun n => back n⟩
  meant_inj.commRing meant ((congrArg (· * _) Nat.cast_zero).trans (zero_mul _)) ((congrArg (· * _) ((congrArg _ c.ok.2.2.1).trans (ZMod.natCast_mod ..))).trans unit) meant_add meant_mul
    (fun _ => meant_back _) meant_sub (fun _ _ => meant_back _) (fun _ _ => meant_back _) (fun _ _ => meant_back _) (fun _ => meant_back _) meant_int
/-- **These are the numbers modulo q.** -/
noncomputable def same : Mont c ≃+* ZMod c.q.val := ⟨⟨meant, back, fun _ => meant_inj (meant_back _), meant_back⟩, meant_mul, meant_add⟩
end Mont
end KL.Word
