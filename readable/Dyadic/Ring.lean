-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Dyadic numbers, and rings with a half. -/
import Protocol.Expression
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
noncomputable section
namespace Readable.Direct
abbrev Dyad (c : ℚ) : Prop := c.den.isPowerOfTwo
/-- Numbers are cast as the text writes them (Ex.rational). -/
class Halved (R : Type) [CommRing R] extends RatCast R where
  oneHalf : R
  half_two : oneHalf * 2 = 1
  cast_eq (c : ℚ) : (c : R) = if c.den.isPowerOfTwo then c.num * oneHalf ^ c.den.log2 else fraction c.num c.den
export Halved (oneHalf)
@[reducible] def Halved.of {R : Type} [CommRing R] (oneHalf : R) (h : oneHalf * 2 = 1) : Halved R :=
  { ratCast c := if c.den.isPowerOfTwo then c.num * oneHalf ^ c.den.log2 else fraction c.num c.den, oneHalf, half_two := h, cast_eq _ := rfl }
variable {c d : ℚ} {R S : Type} [CommRing R] [Halved R] [CommRing S] [Halved S]
theorem dyad_iff : Dyad c ↔ ∃ n : ℕ, ∃ m : ℤ, c * 2 ^ n = m := by
  refine ⟨fun ⟨n, e⟩ => ⟨n, c.num, by rw [← c.mul_den_eq_num, e]; simp⟩, fun ⟨n, m, e⟩ => ?_⟩
  obtain rfl : c = Rat.divInt m (2 ^ n) := by rw [Rat.divInt_eq_div, ← e]; simp
  obtain ⟨k, -, u⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (show _ ∣ 2 ^ n by exact_mod_cast Rat.den_dvd m (2 ^ n))
  exact ⟨k, u⟩
namespace Dyad
@[simp] theorem intCast (n : ℤ) : Dyad n := ⟨0, rfl⟩
@[simp] theorem natCast (n : ℕ) : Dyad n := ⟨0, rfl⟩
@[simp] theorem ofNat (n : ℕ) [n.AtLeastTwo] : Dyad ofNat(n) := natCast n
@[simp] theorem zero : Dyad 0 := ⟨0, rfl⟩
@[simp] theorem one : Dyad 1 := ⟨0, rfl⟩
@[simp] theorem neg : Dyad (-c) ↔ Dyad c := .rfl
theorem of_den (h : c.den = 1) : Dyad c := ⟨0, h⟩
theorem mul (h : Dyad c) (g : Dyad d) : Dyad (c * d) := let ⟨n, a, e⟩ := dyad_iff.1 h; let ⟨k, b, f⟩ := dyad_iff.1 g
  dyad_iff.2 ⟨n + k, a * b, by push_cast [← e, ← f]; ring⟩
theorem add (h : Dyad c) (g : Dyad d) : Dyad (c + d) := let ⟨n, a, e⟩ := dyad_iff.1 h; let ⟨k, b, f⟩ := dyad_iff.1 g
  dyad_iff.2 ⟨n + k, a * 2 ^ k + b * 2 ^ n, by push_cast [← e, ← f]; ring⟩
theorem pow (h : Dyad c) : ∀ n : ℕ, Dyad (c ^ n) | 0 => one | n + 1 => pow_succ c n ▸ (pow h n).mul h
@[simp] theorem two_pow (n : ℕ) : Dyad (2 ^ n) := pow (by simp) n
@[simp] theorem two_zpow (e : ℤ) : Dyad (2 ^ e) := by
  obtain ⟨n, rfl | rfl⟩ := e.eq_nat_or_neg; · simp
  exact dyad_iff.2 ⟨n, 1, by simp⟩
end Dyad
namespace Halved
theorem half_pow (n : ℕ) : (oneHalf : R) ^ n * 2 ^ n = 1 := by rw [← mul_pow, half_two, one_pow]
theorem two_unit : IsUnit (2 : R) := .of_mul_eq_one_right _ half_two
theorem cast_of {n : ℕ} {m : ℤ} (e : c * 2 ^ n = m) : (c : R) = m * oneHalf ^ n := by
  obtain ⟨k, u⟩ := dyad_iff.2 ⟨n, m, e⟩
  have : c.num * 2 ^ n = m * 2 ^ k := Int.cast_injective (α := ℚ) (by push_cast; rw [← e, ← c.mul_den_eq_num, u]; push_cast; ring)
  have := congrArg (Int.cast (R := R)) this; push_cast at this
  rw [cast_eq, if_pos ⟨k, u⟩, u, Nat.log2_two_pow]
  linear_combination oneHalf ^ k * oneHalf ^ n * this - c.num * oneHalf ^ k * half_pow (R := R) n + m * oneHalf ^ n * half_pow (R := R) k
@[simp] theorem cast_intCast (n : ℤ) : ((n : ℚ) : R) = n := by simpa using cast_of (R := R) (n := 0) (m := n) (mul_one _)
@[simp] theorem cast_natCast (n : ℕ) : ((n : ℚ) : R) = n := (cast_intCast n).trans (Int.cast_natCast n)
/-- A whole number is cast as its numerator. -/
@[simp low] theorem cast_whole (h : c.num = c) : (c : R) = c.num := by rw [← h, cast_intCast, Rat.num_intCast]
theorem cast_mul_of_ne_zero (h : Dyad c) (g : Dyad d) : ((c * d : ℚ) : R) = c * d := by
  obtain ⟨n, a, e⟩ := dyad_iff.1 h; obtain ⟨k, b, f⟩ := dyad_iff.1 g
  rw [cast_of e, cast_of f, cast_of (n := n + k) (m := a * b) (by push_cast [← e, ← f]; ring)]; push_cast; ring
theorem cast_add_of_ne_zero (h : Dyad c) (g : Dyad d) : ((c + d : ℚ) : R) = c + d := by
  obtain ⟨n, a, e⟩ := dyad_iff.1 h; obtain ⟨k, b, f⟩ := dyad_iff.1 g
  rw [cast_of e, cast_of f, cast_of (n := n + k) (m := a * 2 ^ k + b * 2 ^ n) (by push_cast [← e, ← f]; ring)]; push_cast
  linear_combination a * oneHalf ^ n * half_pow (R := R) k + b * oneHalf ^ k * half_pow (R := R) n
@[simp] theorem cast_neg_one : ((-1 : ℚ) : R) = -1 := by simpa using cast_intCast (R := R) (-1)
theorem cast_neg (h : Dyad c) : ((-c : ℚ) : R) = -c := by rw [← neg_one_mul, cast_mul_of_ne_zero (by simp) h]; simp
@[simp] theorem cast_two_pow (n : ℕ) : ((2 ^ n : ℚ) : R) = 2 ^ n := by simpa using cast_natCast (R := R) (2 ^ n)
@[simp] theorem map_half (φ : R →+* S) : φ oneHalf = oneHalf := by
  have := congrArg φ half_two; rw [map_mul, map_ofNat, map_one] at this
  linear_combination oneHalf * this - φ oneHalf * half_two (R := S)
@[simp] theorem map_cast (φ : R →+* S) : φ c = c := by rw [cast_eq, cast_eq]; split <;> simp
end Halved
/-- **The dyadic numbers.** -/
def Dya : Type := Localization.subalgebra.ofField ℚ (.powers (2 : ℤ)) (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)
deriving CommRing, IsDomain
namespace Dya
instance : IsLocalization.Away (2 : ℤ) Dya := by
  have := Localization.subalgebra.isLocalization_ofField ℚ (.powers (2 : ℤ)) (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)
  rwa [Subsingleton.elim (Subalgebra.algebra _) (Ring.toIntAlgebra _)] at this
instance : Halved Dya := .of (IsLocalization.Away.invSelf (2 : ℤ)) ((mul_comm ..).trans (by simpa using IsLocalization.Away.mul_invSelf (S := Dya) (2 : ℤ)))
/-- Into any ring with a half. -/
def into (R : Type) [CommRing R] [Halved R] : Dya →+* R := IsLocalization.Away.lift (g := Int.castRingHom R) (2 : ℤ) (by simpa using Halved.two_unit)
def rat : Dya →+* ℚ := (Subalgebra.val _).toRingHom
theorem rat_inj : Function.Injective rat := Subtype.val_injective
@[simp] theorem rat_half : rat oneHalf = 2⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [map_ofNat] using congrArg rat Halved.half_two)
theorem rat_cast (h : Dyad c) : rat c = c := by obtain ⟨n, m, e⟩ := dyad_iff.1 h; rw [Halved.cast_of e]; simp [← e]
theorem exists_eq (x : Dya) : ∃ n : ℕ, ∃ m : ℤ, x * 2 ^ n = m := let ⟨n, m, e⟩ := IsLocalization.Away.surj (2 : ℤ) x; ⟨n, m, by simpa using e⟩
theorem dyad (x : Dya) : Dyad x.rat := let ⟨n, m, e⟩ := x.exists_eq; dyad_iff.2 ⟨n, m, by simpa [map_ofNat] using congrArg rat e⟩
theorem cast_rat (x : Dya) : (x.rat : Dya) = x := rat_inj (rat_cast x.dyad)
instance : CharZero Dya := rat.charZero
instance : Inhabited Dya := ⟨0⟩
/-- The integer nearest to 0. -/
def lift {n : ℕ} (x : ZMod n) : Dya := x.valMinAbs
@[simp] theorem into_lift {n : ℕ} [Halved (ZMod n)] (x : ZMod n) : into _ (lift x) = x := by simp [lift]
/-- A map on arrays, seen through residues. -/
def push (n : ℕ) (f : (List ℕ → Dya) → List ℕ → Dya) (c : List ℕ → ZMod n) (l : List ℕ) : ZMod n :=
  let x := (f (lift ∘ c) l).rat; x.num * ((n / 2 + 1 : ℕ) : ZMod n) ^ x.den.log2
theorem push_eq {n : ℕ} [Halved (ZMod n)] (odd : n % 2 = 1) (f c l) : push n f c l = into _ (f (lift ∘ c) l) := by
  have : ((n / 2 + 1 : ℕ) : ZMod n) * 2 = 1 := by
    simpa using congrArg (Nat.cast (R := ZMod n)) (show (n / 2 + 1) * 2 = n + 1 by omega)
  have : ((n / 2 + 1 : ℕ) : ZMod n) = oneHalf := by linear_combination oneHalf * this - ((n / 2 + 1 : ℕ) : ZMod n) * Halved.half_two (R := ZMod n)
  rw [push, this]; conv_rhs => rw [← cast_rat (f _ l), Halved.map_cast, Halved.cast_eq (R := ZMod n), if_pos (dyad _)]
end Dya
end Readable.Direct
