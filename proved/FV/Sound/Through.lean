-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums through nested loops. -/
import FV.Op.Sum
namespace FV.Op.Sum
open Finset
variable {A B K : Type} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid K] (f : A → K)

theorem through_append (a b : List (ℕ × A)) (p) : through f (a ++ b) p = through (through f b) a p := by
  induction a generalizing p <;> simp [through, *]
theorem through_shift (ls : List (ℕ × A)) (p q) : through (fun r => f (p + r)) ls q = through f ls (p + q) := by
  induction ls generalizing q <;> simp [through, add_assoc, *]
theorem through_swap (l m : ℕ × A) (ls p) : through f (l :: m :: ls) p = through f (m :: l :: ls) p := by
  simp only [through]; rw [sum_comm]; simp only [add_right_comm]
theorem through_perm {a b : List (ℕ × A)} (h : a.Perm b) : through f a = through f b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => funext p; simp only [through, ih]
  | swap => exact funext (through_swap _ _ _ _)
  | trans _ _ x y => exact x.trans y
/-- A loop of one turn is no loop. -/
theorem through_filter (ls : List (ℕ × A)) : through f (ls.filter (·.1 ≠ 1)) = through f ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => funext p; by_cases h : l.1 = 1 <;> simp [through, h, ← ih]
/-- Two loops of which the outer goes on where the inner ends. -/
theorem through_fuse (n m : ℕ) (d : A) (ls p) : through f ((n * m, d) :: ls) p = through f ((n, m • d) :: (m, d) :: ls) p := by
  simp only [through]
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.succ_mul, sum_range_add _ (n * m), ih, sum_range_succ, add_smul, mul_smul, add_assoc]
theorem through_map (φ : B →+ A) (ls : List (ℕ × B)) (p) : through f (ls.map fun l => (l.1, φ l.2)) (φ p) = through (f ∘ φ) ls p := by
  induction ls generalizing p with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons, through, ← ih, map_add, map_nsmul]
end FV.Op.Sum
