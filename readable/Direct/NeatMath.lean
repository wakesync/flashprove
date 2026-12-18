-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums under eq, and the luck of tests that add public numbers. -/
import Direct.Logic
noncomputable section
namespace Readable.Direct
open Finset
theorem sum_halves (n) (g : ℕ → F) : ∑ y ∈ range (2 ^ (n + 1)), g y = ∑ y ∈ range (2 ^ n), (g (2 * y) + g (2 * y + 1)) := by
  rw [pow_succ']; induction 2 ^ n with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]
theorem sum_take {r : List F} {m} (h : m ≤ r.length) (g : ℕ → F) :
    ∑ j ∈ range (2 ^ m), eqF (r.take m) j * g j = ∑ y ∈ range (2 ^ r.length), eqF r y * g (y % 2 ^ m) := by
  induction r generalizing m g with
  | nil => simp_all
  | cons x r ih =>
    have half y : 2 * y / 2 = y ∧ (2 * y + 1) / 2 = y := by omega
    rw [List.length_cons, sum_halves]
    obtain _ | m := m
    · rw [List.take_zero, ← List.take_zero (l := r), ih zero_le]
      exact sum_congr rfl fun y _ => by simp [eqF, half, Nat.mod_one]; ring
    have := ih (m := m) (by simpa using h) fun j => (1 - x) * g (2 * j) + x * g (2 * j + 1)
    rw [sum_halves]; convert this using 2 with j _ y
    · simp [eqF, half]; ring
    · have a : 2 * y % 2 ^ (m + 1) = 2 * (y % 2 ^ m) := by rw [pow_succ', Nat.mul_mod_mul_left]
      have b : (2 * y + 1) % 2 ^ (m + 1) = 2 * (y % 2 ^ m) + 1 := by rw [pow_succ', Nat.mod_mul, (half y).2]; omega
      simp [eqF, half, a, b]; ring
end Readable.Direct
