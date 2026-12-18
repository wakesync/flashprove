-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalIntFast.lean: the forms in which the scalars of KL/EvalInt run. -/
import KL.EvalInt
namespace KL.Eval
theorem shiftRight_eq (x : ℤ) (k : ℕ) : x >>> k = x / 2 ^ k := by rw [Int.shiftRight_eq_div_pow]; push_cast; rfl
def roundFast (x : ℤ) : ℕ → ℤ | 0 => x | k + 1 => (x >>> k + 1) / 2
@[csimp] theorem round_fast : @round = @roundFast := by
  funext x k; cases k; · simp [round, roundFast]
  rename_i k; have p : (0 : ℤ) < 2 ^ k := by positivity
  simp only [round, roundFast, shiftRight_eq]; rw [pow_succ, Int.mul_ediv_cancel _ two_ne_zero, ← Int.ediv_ediv_of_nonneg p.le, ← Int.add_mul_ediv_right _ 1 p.ne', one_mul]
def bitFast (x : ℤ) (i : ℕ) : ℤ := x >>> i % 2
@[csimp] theorem bit_fast : @bitOf = @bitFast := by funext x i; rw [bitFast, shiftRight_eq, bitOf]
def onBitsFrom : List ℤ → ℤ → ℤ → ℤ | [], _, s => s | a :: more, x, s => onBitsFrom more (x / 2) (s + a * (x % 2))
theorem onBitsFrom_eq (l x s) : onBitsFrom l x s = s + onBits l x := by
  induction l generalizing x s with
  | nil => simp [onBitsFrom, onBits]
  | cons a l ih => simp [onBitsFrom, ih, onBits, bitOf, List.mapIdx_cons, pow_succ', Int.ediv_ediv_of_nonneg, add_assoc]
def onBitsFast (l : List ℤ) (x : ℤ) : ℤ := onBitsFrom l x 0
@[csimp] theorem onBits_fast : @onBits = @onBitsFast := by funext l x; rw [onBitsFast, onBitsFrom_eq, zero_add]
end KL.Eval
