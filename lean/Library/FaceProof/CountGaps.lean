-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/CountGaps.lean: facts on firstMaximum and largest.
-/
import Face.Reply
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Div

set_option autoImplicit false

namespace FlashProve.Count
open Finset

theorem firstMaximum_succ (n : ℕ) (row : Row) :
    firstMaximum (n + 1) row = if row n > row (firstMaximum n row) then n else firstMaximum n row := by
  simp [firstMaximum, List.range_succ]

theorem firstMaximum_spec (n : ℕ) (row : Row) :
    (0 < n → firstMaximum n row < n) ∧ (∀ i < n, row i ≤ row (firstMaximum n row)) ∧
      ∀ i < firstMaximum n row, row i < row (firstMaximum n row) := by
  induction n with
  | zero => simp [firstMaximum]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h0 : firstMaximum n row ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp [firstMaximum]
      · exact (h1 h).le
    rw [firstMaximum_succ]
    split_ifs with h
    · refine ⟨fun _ => by omega, fun i hi => ?_, fun i hi => (h2 i hi).trans_lt h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ((h2 i hi).trans_lt h).le
      · exact le_rfl
    · refine ⟨fun _ => by omega, fun i hi => ?_, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 i hi
      · exact not_lt.1 h

theorem le_largest {n i : ℕ} (row : Row) (hi : i < n) : row i ≤ largest n row := (firstMaximum_spec n row).2.1 i hi

theorem largest_le {n : ℕ} {row : Row} {bound : ℤ} (hn : 0 < n) (h : ∀ i < n, row i ≤ bound) : largest n row ≤ bound :=
  h _ ((firstMaximum_spec n row).1 hn)

end FlashProve.Count
