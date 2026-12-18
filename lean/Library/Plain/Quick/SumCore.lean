-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Plain/Quick/SumCore.lean: ring and cast facts of the field F, and sum facts, without Mathlib, for the proofs inside the files of code.
Each ring identity is fring's (grind in Fin p).
-/
import HashCore.Cells
import Std.Data.HashMap
namespace HashCore
@[simp] theorem sumTo_zero' {α : Type} [Add α] [Zero α] (f : Nat → α) : sumTo 0 f = 0 := rfl
end HashCore
namespace HashCore.F
theorem val_natCast_c (n : Nat) : ((n : F)).val = n % p := val_ofNat n
@[simp] theorem cast_val_c (a : F) : ((a.val : Nat) : F) = a := ext (by rw [val_natCast_c, Nat.mod_eq_of_lt a.isLt])
@[simp] theorem natCast_add (m n : Nat) : ((m + n : Nat) : F) = (m : F) + (n : F) := ext (by rw [val_natCast_c, val_add, val_natCast_c, val_natCast_c, Nat.add_mod])
@[simp] theorem natCast_mul (m n : Nat) : ((m * n : Nat) : F) = (m : F) * (n : F) := ext (by rw [val_natCast_c, val_mul, val_natCast_c, val_natCast_c, Nat.mul_mod])
@[simp] theorem natCast_zero : ((0 : Nat) : F) = 0 := rfl
@[simp] theorem ofNat_eq_natCast (n : Nat) : ofNat n = (n : F) := rfl
end HashCore.F
namespace HashCore
open HashCore.F
@[simp] theorem F.pow_zero (a : F) : a ^ 0 = 1 := rfl
end HashCore
