-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdLog.lean: exponents of T, modulo 2 ^ 127 - 1, on two words. -/
import KL.ThirdWord
import KL.WordRun
set_option exponentiation.threshold 400
namespace KL.Third
open Function Word Run

local notation "ℓ" => 170141183460469231731687303715884105727
theorem ell_eq : ell = ℓ := by decide +kernel
def Zl := {a : W // a.val < ℓ}
namespace Zl
theorem trim_ok (l h : UInt64) (hn : l.toNat + 2 ^ 64 * h.toNat < 2 * ℓ) : let d := h + cy l 1
    (pick (d >>> (63 : UInt64)) l (l + 1)).toNat + 2 ^ 64 * (pick (d >>> (63 : UInt64)) h (d &&& low63)).toNat = (l.toNat + 2 ^ 64 * h.toNat) % ℓ := by
  intro d
  have a := cy_n l 1; have b := cy_n h (cy l 1); have t := shr d 63 63 rfl; have m := low63_nat d; have := l.toNat_lt
  rw [UInt64.toNat_one] at a
  by_cases g : l.toNat + 2 ^ 64 * h.toNat < ℓ
  · rw [pick0 (by unfold d at *; omega), pick0 (by unfold d at *; omega), Nat.mod_eq_of_lt g]
  · rw [pick1 (by unfold d at *; omega), pick1 (by unfold d at *; omega)]; unfold d at *; omega
/-- The residue of a number under 2 l. -/
@[inline] def trim (l h : UInt64) (hn : l.toNat + 2 ^ 64 * h.toNat < 2 * ℓ) : Zl := let d := h + cy l 1; let t := d >>> 63
  have lt := (trim_ok l h hn).trans_lt (Nat.mod_lt _ (by omega)); ⟨⟨pick t l (l + 1), pick t h (d &&& low63), lt.trans (by decide)⟩, lt⟩
@[inline] def fold {β : Type} (k : UInt64 → UInt64 → β) (t0 t1 t2 t3 : UInt64) : β := let a := t2 * (2 : UInt64) + (t1 >>> (63 : UInt64))
  k (t0 + a) ((t1 &&& low63) + (t3 * (2 : UInt64) + (t2 >>> (63 : UInt64))) + cy t0 a)
theorem fold_ok {t0 t1 t2 t3} (hn : Word.num t0 t1 t2 t3 0 ≤ (ℓ - 1) * (ℓ - 1)) : let x := fold (·.toNat + 2 ^ 64 * ·.toNat) t0 t1 t2 t3; x < 2 * ℓ ∧ x % ℓ = Word.num t0 t1 t2 t3 0 % ℓ := by
  have := t0.toNat_lt; have := t1.toNat_lt; have := t2.toNat_lt
  have c := cy_n t0 (t2 * (2 : UInt64) + (t1 >>> (63 : UInt64)))
  have h3 : t3.toNat < 2 ^ 62 := by simp only [Word.num] at hn; omega
  have e1 : (t2 * (2 : UInt64) + (t1 >>> (63 : UInt64))).toNat = 2 * (t2.toNat % 2 ^ 63) + t1.toNat / 2 ^ 63 := by rw [UInt64.toNat_add, UInt64.toNat_mul, shr _ 63 63 rfl, show (2 : UInt64).toNat = 2 from rfl]; omega
  have e2 : (t3 * (2 : UInt64) + (t2 >>> (63 : UInt64))).toNat = 2 * t3.toNat + t2.toNat / 2 ^ 63 := by rw [UInt64.toNat_add, UInt64.toNat_mul, shr _ 63 63 rfl, show (2 : UInt64).toNat = 2 from rfl]; omega
  have e3 : ((t1 &&& low63) + (t3 * (2 : UInt64) + (t2 >>> (63 : UInt64)))).toNat = t1.toNat % 2 ^ 63 + (2 * t3.toNat + t2.toNat / 2 ^ 63) := by rw [UInt64.toNat_add, e2, low63_nat]; omega
  simp only [fold, Word.num, UInt64.toNat_add _ (cy ..), e1, e3, UInt64.toNat_zero] at *
  have := Nat.div_add_mod t1.toNat (2 ^ 63); have := Nat.div_add_mod t2.toNat (2 ^ 63); have := Nat.mod_lt t1.toNat (show 0 < 2 ^ 63 by decide); have := Nat.mod_lt t2.toNat (show 0 < 2 ^ 63 by decide)
  generalize t1.toNat / 2 ^ 63 = a, t1.toNat % 2 ^ 63 = b, t2.toNat / 2 ^ 63 = c, t2.toNat % 2 ^ 63 = d at *
  rw [Nat.mod_eq_of_lt (a := _ + _) (b := 2 ^ 64) (by omega)]
  refine ⟨by omega, ?_⟩
  rw [← Nat.add_mul_mod_self_left _ ℓ (a + 2 * t2.toNat + 2 ^ 65 * t3.toNat)]
  congr 1; omega
theorem times_ok (a b : Zl) : let x := wide a.1 b.1 0 0 (fold (·.toNat + 2 ^ 64 * ·.toNat)); x < 2 * ℓ ∧ x % ℓ = a.1.val * b.1.val % ℓ := by
  obtain ⟨t0, t1, t2, t3, e, n⟩ := wide_ok a.1 b.1 0 0 (fold (·.toNat + 2 ^ 64 * ·.toNat))
  replace n : _ = a.1.val * b.1.val := n
  rw [e, ← n]; exact fold_ok (n ▸ Nat.mul_le_mul (by have := a.2; omega) (by have := b.2; omega))
variable (a b : Zl)
theorem add_ok : (a.1.lo + b.1.lo).toNat + 2 ^ 64 * (a.1.hi + b.1.hi + cy a.1.lo b.1.lo).toNat = a.1.val + b.1.val := by
  have := cy_n a.1.lo b.1.lo; have := a.2; have := b.2; simp only [W.val, UInt64.toNat_add _ (cy ..), UInt64.toNat_add a.1.hi] at *; omega
theorem neg_ok : (0 - 1 - b.1.lo).toNat + 2 ^ 64 * (low63 - b.1.hi).toNat + b.1.val = ℓ := by
  have := bw_n (0 - 1) b.1.lo; have := bw_n low63 b.1.hi; have := b.2; have := b.1.lo.toNat_lt
  have : (0 - 1 : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have : low63.toNat = 2 ^ 63 - 1 := rfl
  simp only [W.val] at *; omega
@[inline] def neg : Zl := trim (0 - 1 - b.1.lo) (low63 - b.1.hi) (by have := neg_ok b; omega)
@[always_inline] instance : Add Zl := ⟨fun a b => trim _ _ ((add_ok a b).trans_lt (by have := a.2; have := b.2; omega))⟩
@[always_inline] instance : Sub Zl := ⟨fun a b => a + b.neg⟩
@[always_inline] instance : Mul Zl := ⟨fun a b => trim (wide a.1 b.1 0 0 (fold fun x _ => x)) (wide a.1 b.1 0 0 (fold fun _ y => y)) (times_ok a b).1⟩
instance : Zero Zl := ⟨0, by decide⟩
instance : One Zl := ⟨1, by decide⟩
def ofNat (n : ℕ) : Zl := ⟨Word.ofNat (n % ℓ), by rw [val_ofNat]; omega⟩
instance : IntCast Zl := ⟨fun z => ofNat (z % ℓ).toNat⟩
instance : DecidableEq Zl := inferInstanceAs (DecidableEq (Subtype _))
/-- a + 2 ^ 64 b. -/
@[inline] def ofWords (a b : UInt64) : Zl := trim a (b &&& low63) (by have := low63_nat b; have := a.toNat_lt; omega) + ⟨⟨b >>> 63, 0, (UInt64.toNat_lt _).trans (by decide)⟩, (UInt64.toNat_lt _).trans (by decide)⟩
def meant : ZMod ell := a.1.val
theorem cast_mod (n : ℕ) : ((n % ℓ : ℕ) : ZMod ell) = n := by rw [← ell_eq, ZMod.natCast_mod]
theorem trim_val (l h hn) : (trim l h hn).meant = (l.toNat + 2 ^ 64 * h.toNat : ℕ) := (congrArg _ (trim_ok l h hn)).trans (cast_mod _)
theorem meant_val : a.meant.val = a.1.val := ZMod.val_cast_of_lt (a.2.trans_eq ell_eq.symm)
theorem meant_inj : Injective meant := fun a b h => Subtype.ext (W.ext (by rw [← meant_val, h, meant_val]))
theorem meant_nat (n : ℕ) : (ofNat n).meant = n := by rw [meant, ofNat, val_ofNat, Nat.mod_eq_of_lt (by omega), cast_mod]
theorem meant_int (z : ℤ) : (z : Zl).meant = z := by
  rw [show (z : Zl) = ofNat _ from rfl, meant_nat, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), show (ℓ : ℤ) = ell by rw [ell_eq]; rfl, ZMod.intCast_mod]
theorem meant_add : (a + b).meant = a.meant + b.meant := (trim_val ..).trans (by rw [add_ok, Nat.cast_add]; rfl)
theorem meant_neg : b.neg.meant = -b.meant := (trim_val ..).trans (eq_neg_of_add_eq_zero_left (by rw [meant, ← Nat.cast_add, neg_ok, ← ell_eq, ZMod.natCast_self]))
theorem meant_sub : (a - b).meant = a.meant - b.meant := (meant_add ..).trans (by rw [meant_neg, sub_eq_add_neg])
theorem meant_mul : (a * b).meant = a.meant * b.meant := (trim_val ..).trans (by rw [← cast_mod]; exact (congrArg _ (times_ok a b).2).trans ((cast_mod _).trans (Nat.cast_mul ..)))
theorem meant_words (a b : UInt64) : (ofWords a b).meant = (a.toNat + 2 ^ 64 * b.toNat : ℕ) := by
  rw [ofWords, meant_add, trim_val, meant, ← Nat.cast_add, ← cast_mod, ← cast_mod (_ + 2 ^ 64 * b.toNat), low63_nat, W.val, shr b 63 63 rfl, ← Nat.add_mul_mod_self_left _ ℓ (b.toNat / 2 ^ 63)]
  congr 2; have := b.toNat_lt; simp only [UInt64.toNat_zero]; omega
noncomputable instance ring : CommRing Zl :=
  letI : Neg Zl := ⟨neg⟩; letI : SMul ℕ Zl := ⟨fun n a => ofNat n * a⟩; letI : SMul ℤ Zl := ⟨fun n a => (n : Zl) * a⟩
  letI : Pow Zl ℕ := ⟨fun a n => ofNat (a.1.val ^ n)⟩; letI : NatCast Zl := ⟨ofNat⟩
  meant_inj.commRing meant Nat.cast_zero Nat.cast_one meant_add meant_mul meant_neg meant_sub (fun n a => (meant_mul ..).trans (by rw [meant_nat, nsmul_eq_mul]))
    (fun n a => (meant_mul ..).trans (by rw [meant_int, zsmul_eq_mul])) (fun a n => (meant_nat _).trans (Nat.cast_pow ..)) meant_nat meant_int
noncomputable def same : Zl →+* ZMod ell := ⟨⟨⟨meant, Nat.cast_one⟩, meant_mul⟩, Nat.cast_zero, meant_add⟩
/-- T to this power. -/
@[inline] def exp : Y := powT a.1.lo a.1.hi
theorem exp_g : a.exp.g = Gf.exp a.meant := by rw [exp, powT_g, Gf.exp, meant_val]; rfl
end Zl
end KL.Third
