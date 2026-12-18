-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/Seeds.lean: the share where no seed of n passes.

-/
import Theory.Cube2.Draw2
import Theory.Cube2.Rho

set_option autoImplicit false

namespace Cube2
open Finset HZ Cube Cube.Par
open scoped Classical

/-- No seed of n passes. -/
theorem share_all {X : Type} [Fintype X] {n : ℕ} (E : X → Prop) :
    share (fun ω : Fin n → X => ∀ i, E (ω i)) = share E ^ n := by
  have h := avg_pi n (fun _ : Fin n => fun x : X => if E x then (1 : ℝ) else 0)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  unfold share
  refine (avg_congr fun ω => ?_).trans h
  by_cases hE : ∀ i, E (ω i)
  · rw [if_pos hE]
    exact (prod_eq_one fun i _ => if_pos (hE i)).symm
  · rw [if_neg hE]
    obtain ⟨i, hi⟩ := not_forall.1 hE
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

end Cube2
