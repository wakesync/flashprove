-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Base/Field.lean: F is a finite field whose operations are the executable ones.
-/
import HashCoreProof.Base.Primes
namespace HashCore
namespace F

/-- The residue class of a field word. -/
def toZ (a : F) : ZMod p := (a.val : ZMod p)

theorem val_lt (a : F) : a.val < p := a.isLt
theorem val_injective : Function.Injective F.val := fun _ _ h => ext h

theorem toZ_injective : Function.Injective toZ := fun a b h => by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at this
  exact val_injective this

theorem toZ_ofNat (n : ℕ) : toZ (ofNat n) = n := by simp [toZ, val_ofNat]
theorem toZ_natCast (n : ℕ) : toZ (n : F) = n := toZ_ofNat n
theorem toZ_zero : toZ 0 = 0 := (toZ_ofNat 0).trans Nat.cast_zero
theorem toZ_one : toZ 1 = 1 := (toZ_ofNat 1).trans Nat.cast_one
theorem toZ_intCast (z : ℤ) : toZ (z : F) = z := by
  change toZ (ofNat _) = _
  have : (0 : ℤ) ≤ z % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast p_pos.ne')
  rw [toZ_ofNat, ← Int.cast_natCast, Int.toNat_of_nonneg this, ZMod.intCast_mod]
theorem toZ_add (a b : F) : toZ (a + b) = toZ a + toZ b := by
  have : (a + b).val = (a.val + b.val) % p := val_add a b
  simp [toZ, this]
theorem toZ_mul (a b : F) : toZ (a * b) = toZ a * toZ b := by
  have : (a * b).val = (a.val * b.val) % p := val_mul a b
  simp [toZ, this]
theorem toZ_sub (a b : F) : toZ (a - b) = toZ a - toZ b := by
  have : (a - b).val = (p - b.val + a.val) % p := val_sub a b
  simp only [toZ, this, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub b.val_lt.le, ZMod.natCast_self]
  ring
theorem toZ_neg (a : F) : toZ (-a) = -toZ a := by
  have : (-a).val = (p - a.val) % p := val_neg a
  simp only [toZ, this, ZMod.natCast_mod, Nat.cast_sub a.val_lt.le, ZMod.natCast_self]
  ring
theorem toZ_powFuel : ∀ (f : ℕ) (a : F) (n : ℕ), n ≤ f → toZ (powFuel f a n) = toZ a ^ n
  | 0, a, n, h => by
    obtain rfl : n = 0 := by omega
    simp [powFuel, toZ_one]
  | f + 1, a, n, h => by
    rw [powFuel]
    split_ifs with h0 h1
    · simp [h0, toZ_one]
    · rw [toZ_mul, toZ_powFuel f _ _ (by omega), toZ_mul, ← sq, ← pow_mul, ← pow_succ']
      congr 1; omega
    · rw [toZ_powFuel f _ _ (by omega), toZ_mul, ← sq, ← pow_mul]
      congr 1; omega
theorem toZ_pow (a : F) (n : ℕ) : toZ (a ^ n) = toZ a ^ n := toZ_powFuel n a n le_rfl
theorem toZ_inv (a : F) : toZ a⁻¹ = (toZ a)⁻¹ := by
  change toZ (a ^ (p - 2)) = _
  rw [toZ_pow]
  by_cases h : toZ a = 0
  · rw [h, inv_zero, zero_pow (by decide +kernel)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show p - 2 + 1 = p - 1 by decide +kernel]
    exact ZMod.pow_card_sub_one_eq_one h

instance : Div F := ⟨fun a b => a * b⁻¹⟩
instance : SMul ℕ F := ⟨fun n a => (n : F) * a⟩
instance : SMul ℤ F := ⟨fun n a => (n : F) * a⟩
instance : Pow F ℤ := ⟨fun a z => match z with | .ofNat n => a ^ n | .negSucc n => (a ^ (n + 1))⁻¹⟩
instance : NNRatCast F := ⟨fun r => (r.num : F) * (r.den : F)⁻¹⟩
instance : RatCast F := ⟨fun r => (r.num : F) * (r.den : F)⁻¹⟩
instance : SMul ℚ≥0 F := ⟨fun r a => (r : F) * a⟩
instance : SMul ℚ F := ⟨fun r a => (r : F) * a⟩

theorem toZ_nnrat (r : ℚ≥0) : toZ (r : F) = r := by
  change toZ (_ * _) = _
  rw [toZ_mul, toZ_inv, toZ_natCast, toZ_natCast, NNRat.cast_def, div_eq_mul_inv]
theorem toZ_rat (r : ℚ) : toZ (r : F) = r := by
  change toZ (_ * _) = _
  rw [toZ_mul, toZ_inv, toZ_natCast, toZ_intCast, Rat.cast_def, div_eq_mul_inv]

instance instField : Field F :=
  toZ_injective.field toZ toZ_zero toZ_one toZ_add toZ_mul toZ_neg toZ_sub toZ_inv
    (fun a b => by change toZ (_ * _) = _; rw [toZ_mul, toZ_inv, div_eq_mul_inv])
    (fun n a => by change toZ (_ * _) = _; rw [toZ_mul, toZ_natCast, nsmul_eq_mul])
    (fun n a => by change toZ (_ * _) = _; rw [toZ_mul, toZ_intCast, zsmul_eq_mul])
    (fun n a => by change toZ (_ * _) = _; rw [toZ_mul, toZ_nnrat, NNRat.smul_def])
    (fun n a => by change toZ (_ * _) = _; rw [toZ_mul, toZ_rat, Rat.smul_def])
    toZ_pow
    (fun a z => by
      cases z with
      | ofNat n => change toZ (a ^ n) = _; rw [toZ_pow]; simp
      | negSucc n => change toZ (a ^ (n + 1))⁻¹ = _; rw [toZ_inv, toZ_pow]; simp)
    toZ_natCast toZ_intCast toZ_nnrat toZ_rat

@[simp] theorem ofNat_eq (n : ℕ) : ofNat n = (n : F) := rfl
@[simp] theorem ofInt_eq (z : ℤ) : ofInt z = (z : F) := rfl
@[simp] theorem cast_val (a : F) : (a.val : F) = a :=
  val_injective ((val_ofNat _).trans (Nat.mod_eq_of_lt a.val_lt))

end F

end HashCore
