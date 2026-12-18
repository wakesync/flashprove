-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCore/Fast/Defs.lean: fast twins of the definitions of HashCore/Defs.lean, each proved equal.
-/
import HashCore.Defs
import Std.Data.HashMap.Lemmas
namespace HashCore

universe u v

/-- The loop of sumTo: adds f i, .., f (i + k - 1) to acc. -/
@[specialize] def sumTo.go {α : Type} [Add α] (f : Nat → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | k + 1, i, acc => go f k (i + 1) (acc + f i)

/-- sumTo as a loop. -/
@[inline] def sumTo.fast {α : Type} [Add α] [Zero α] (n : Nat) (f : Nat → α) : α :=
  sumTo.go f n 0 0

theorem sumTo.go_eq {α : Type} [Add α] [Zero α] (f : Nat → α) (k i : Nat) :
    sumTo.go f k i (sumTo i f) = sumTo (i + k) f := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have := ih (i + 1)
    simp only [sumTo.go]
    rw [show i + (k + 1) = i + 1 + k by omega, ← this]
    rfl

@[csimp] theorem sumTo_eq_fast : @sumTo = @sumTo.fast := by
  funext α _ _ n f
  have := sumTo.go_eq f n 0
  rw [Nat.zero_add] at this
  exact this.symm

/-- The loop of prodTo: multiplies acc by f i, .., f (i + k - 1). -/
@[specialize] def prodTo.go {α : Type} [Mul α] (f : Nat → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | k + 1, i, acc => go f k (i + 1) (acc * f i)

/-- prodTo as a loop. -/
@[inline] def prodTo.fast {α : Type} [Mul α] [One α] (n : Nat) (f : Nat → α) : α :=
  prodTo.go f n 0 1

theorem prodTo.go_eq {α : Type} [Mul α] [One α] (f : Nat → α) (k i : Nat) :
    prodTo.go f k i (prodTo i f) = prodTo (i + k) f := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have := ih (i + 1)
    simp only [prodTo.go]
    rw [show i + (k + 1) = i + 1 + k by omega, ← this]
    rfl

@[csimp] theorem prodTo_eq_fast : @prodTo = @prodTo.fast := by
  funext α _ _ n f
  have := prodTo.go_eq f n 0
  rw [Nat.zero_add] at this
  exact this.symm

/-- The four words of a digest, low word first. A read of a word or a byte of a digest as a number is a
shift of a big number, with a new number each time; here a digest pays three shifts, and reads are on
machine words. -/
structure Dig4 where
  (w0 w1 w2 w3 : UInt64)

/-- The words of a digest. -/
def Dig.w4 (d : Dig) : Dig4 :=
  let n := d.toNat
  ⟨n.toUInt64, (n >>> 64).toUInt64, (n >>> 128).toUInt64, (n >>> 192).toUInt64⟩

end HashCore
