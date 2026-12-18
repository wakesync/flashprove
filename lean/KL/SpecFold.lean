-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecFold.lean: the triangle of tiles, folded so that all rows have as many. -/
import KL.SpecReach
namespace KL.Spec
/-- 2 half rows of half + 1 tiles. -/
class Fold where
  on : Bool
  half : ℕ
namespace Fold
instance off : Fold := ⟨false, 0⟩
@[simp] theorem off_on : off.on = false := rfl
variable [Fold]
/-- The spans of a tile's queries and keys. A spare tile has later keys. -/
def row (j : ℕ) : ℕ := let a := j / (half + 1); let f := j % (half + 1); if f ≤ a then a else if f = half then a / 2 * 4 + a % 2 else 2 * half - 1 - a
def column (j : ℕ) : ℕ := let a := j / (half + 1); let f := j % (half + 1); if f ≤ a then a - f else if f = half then a / 2 * 4 + a % 2 + 1 else half - 1 - f
def place (s k : ℕ) : ℕ := (half + 1) * (if s < k then s / 4 * 2 + s % 4 else if s - k ≤ half then s else 2 * half - 1 - s) + if s < k then half else if s - k ≤ half then s - k else half - 1 - k
def last (s : ℕ) : ℕ := if s % 4 < 2 ∧ s / 4 * 2 + s % 4 < half then s + 1 else s
/-- The last span of keys that a span has a tile for. -/
def most (s : ℕ) : ℕ := cond on (last s) s
theorem le_most (s : ℕ) : s ≤ most s ∧ most s ≤ s + 1 := by unfold most last; cases on <;> simp only [cond] <;> (try split_ifs) <;> omega
theorem placed {s k} (hs : s < 2 * half) (hk : k ≤ last s) : row (place s k) = s ∧ column (place s k) = k ∧ place s k < 2 * half * (half + 1) ∧ k < 2 * half := by
  unfold row column place last at *
  generalize ha : (if s < k then s / 4 * 2 + s % 4 else _) = a; generalize hf : (if s < k then half else _) = f
  have : a + 1 ≤ 2 * half ∧ f < half + 1 := by split_ifs at * <;> omega
  have m := Nat.mul_le_mul_left (half + 1) this.1
  rw [Nat.mul_succ, Nat.mul_comm _ (2 * half)] at m
  simp only [Nat.mul_add_div half.succ_pos, Nat.mul_add_mod, Nat.div_eq_of_lt this.2, Nat.mod_eq_of_lt this.2]
  split_ifs at * <;> omega
theorem found {j} (h : j < 2 * half * (half + 1)) : row j < 2 * half ∧ j = place (row j) (column j) ∧ column j ≤ last (row j) := by
  have p := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ h : j < (half + 1) * (2 * half)); have q : j % (half + 1) < half + 1 := Nat.mod_lt j half.succ_pos; have := Nat.div_add_mod j (half + 1)
  generalize r : row j = s; generalize c : column j = k
  simp only [row, column] at r c
  generalize j / (half + 1) = a at *; generalize j % (half + 1) = f at *
  refine ⟨by split_ifs at r <;> omega, this.symm.trans ?_, by unfold last; split_ifs at * <;> omega⟩
  unfold place; congr 1; exacts [congrArg _ (by split_ifs at * <;> omega), by split_ifs at * <;> omega]
omit [Fold] in
@[simp] theorem most_off (s) : @most off s = s := rfl
end Fold
class Folds [Reach] [Fold] (B : Batch) : Prop where
  out : Fold.on → B.spans = 2 * Fold.half ∧ B.spans ≤ Reach.spans
instance [Reach] (B) : Folds B := ⟨nofun⟩
end KL.Spec
