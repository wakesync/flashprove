-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Floor/Bounds.lean: the bound |x| ≤ 2^k, and bounds on sums, differences and products of what has a bound.
-/
import Mathlib.Tactic
import HashCore.Fast.Defs

namespace HashCore.Floor

/-- |x| is at most 2^k. -/
def Bd (k : ℕ) (x : ℤ) : Prop := |x| ≤ 2 ^ k

namespace Bd
variable {a b : ℕ} {x y : ℤ}
theorem add (h : Bd a x) (h' : Bd b y) : Bd (max a b + 1) (x + y) := by
  unfold Bd at *
  have h1 : (2 : ℤ) ^ a ≤ 2 ^ max a b := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have h2 : (2 : ℤ) ^ b ≤ 2 ^ max a b := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have h3 := abs_add_le x y
  rw [pow_succ]
  linarith
theorem sub (h : Bd a x) (h' : Bd b y) : Bd (max a b + 1) (x - y) := by
  have h2 : Bd b (-y) := by unfold Bd at *; rwa [abs_neg]
  rw [sub_eq_add_neg]
  exact h.add h2
theorem mul (h : Bd a x) (h' : Bd b y) : Bd (a + b) (x * y) := by
  unfold Bd at *
  rw [abs_mul, pow_add]
  exact mul_le_mul h h' (abs_nonneg _) (by positivity)
end Bd

/-- Sums, differences and products of what has a bound. -/
macro "bd" : tactic => `(tactic| repeat' (first
  | with_reducible assumption
  | with_reducible apply Bd.add
  | with_reducible apply Bd.sub
  | with_reducible apply Bd.mul))

end HashCore.Floor
