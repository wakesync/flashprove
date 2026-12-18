-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HzCover.lean: TWO LEMMAS ON LOG-CONCAVE SEQUENCES.
Both are elementary.

HZ.choose_logconcave: C(n, s + 2) C(n, s) <= C(n, s + 1)^2. HZ.logconcave_min: a positive log-concave
sequence is, between two ends, at least the smaller end.
-/
import Theory.Thin.HzPaid
import Theory.Hl1.HzDist

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HZ
open Finset
open scoped Classical

/-! ## Between the ends -/

theorem choose_logconcave (n s : ℕ) : n.choose (s + 2) * n.choose s ≤ n.choose (s + 1) ^ 2 := by
  have h1 := Nat.choose_succ_right_eq n (s + 1)
  have h2 := Nat.choose_succ_right_eq n s
  have h3 : (n.choose (s + 2) * n.choose s) * ((s + 2) * (n - s)) = n.choose (s + 1) ^ 2 * ((s + 1) * (n - (s + 1))) := by
    calc (n.choose (s + 2) * n.choose s) * ((s + 2) * (n - s)) = (n.choose (s + 1 + 1) * (s + 1 + 1)) * (n.choose s * (n - s)) := by ring
      _ = (n.choose (s + 1) * (n - (s + 1))) * (n.choose (s + 1) * (s + 1)) := by rw [h1, ← h2]
      _ = _ := by ring
  rcases Nat.eq_zero_or_pos ((s + 2) * (n - s)) with h | h
  · have h4 : n - s = 0 := by
      rcases Nat.mul_eq_zero.1 h with h | h <;> omega
    rw [Nat.choose_eq_zero_of_lt (show n < s + 2 by omega), zero_mul]
    exact Nat.zero_le _
  · refine Nat.le_of_mul_le_mul_right ?_ h
    rw [h3]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

/-- A positive sequence whose square beats its neighbours' product is at least the smaller end. -/
theorem logconcave_min (V : ℕ → ℝ) (n : ℕ) (hpos : ∀ s ≤ n, 0 < V s) (hlc : ∀ s, s + 2 ≤ n → V (s + 2) * V s ≤ V (s + 1) ^ 2) (a b : ℕ)
    (hb : b ≤ n) (s : ℕ) (has : a ≤ s) (hsb : s ≤ b) : min (V a) (V b) ≤ V s := by
  -- once it falls it falls
  have hfall : ∀ j, V (j + 1) ≤ V j → ∀ i, j + i + 1 ≤ n → V (j + i + 1) ≤ V (j + i) := fun j hj i => by
    induction i with
    | zero => intro _; exact hj
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hlc (j + i) (by omega)
      have h3 := hpos (j + i) (by omega)
      have h4 := hpos (j + i + 1) (by omega)
      have h5 : V (j + (i + 1) + 1) = V (j + i + 2) := by congr 1
      have h6 : V (j + (i + 1)) = V (j + i + 1) := by congr 1
      rw [h5, h6]
      have h7 : V (j + i + 2) * V (j + i) ≤ V (j + i + 1) * V (j + i) := by nlinarith
      exact le_of_mul_le_mul_right h7 h3
  by_cases h : ∃ j, a ≤ j ∧ j < s ∧ V (j + 1) ≤ V j
  · obtain ⟨j, hj1, hj2, hj3⟩ := h
    refine (min_le_right _ _).trans ?_
    -- V falls from s to b
    have h1 : ∀ i, s + i ≤ b → V (s + i) ≤ V s := fun i => by
      induction i with
      | zero => intro _; exact le_rfl
      | succ i ih =>
        intro hi
        have h2 := hfall j hj3 (s + i - j) (by omega)
        have h3 : j + (s + i - j) = s + i := by omega
        rw [h3] at h2
        exact h2.trans (ih (by omega))
    have h2 := h1 (b - s) (by omega)
    rwa [show s + (b - s) = b by omega] at h2
  · push Not at h
    refine (min_le_left _ _).trans ?_
    have h1 : ∀ i, a + i ≤ s → V a ≤ V (a + i) := fun i => by
      induction i with
      | zero => intro _; exact le_rfl
      | succ i ih =>
        intro hi
        exact (ih (by omega)).trans (h (a + i) (by omega) (by omega)).le
    have h2 := h1 (s - a) (by omega)
    rwa [show a + (s - a) = s by omega] at h2

end HZ
