-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HzDist.lean: THREE RULES ON SHARES.

HZ.share_mono, share_nonneg, share_exists: the share of an event grows with the event, is not negative, and for a union is at most the sum.
No bound on the distance of a matrix stands here.
-/
import Theory.Hl1.HzLine
import Theory.Hl1.HzDrop

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HZ
open Finset
open scoped Classical

theorem share_mono {α : Type*} [Fintype α] {E E' : α → Prop} (h : ∀ a, E a → E' a) : share E ≤ share E' :=
  avg_mono fun a => by
    by_cases h1 : E a
    · rw [if_pos h1, if_pos (h a h1)]
    · rw [if_neg h1]
      split_ifs <;> norm_num

theorem share_nonneg {α : Type*} [Fintype α] (E : α → Prop) : 0 ≤ share E := avg_nonneg fun a => by split_ifs <;> norm_num

theorem share_exists {α J : Type*} [Fintype α] (s : Finset J) (E : J → α → Prop) : share (fun a => ∃ j ∈ s, E j a) ≤ ∑ j ∈ s, share (E j) := by
  unfold share
  rw [← avg_sum]
  refine avg_mono fun a => ?_
  by_cases h : ∃ j ∈ s, E j a
  · rw [if_pos h]
    obtain ⟨j, hj, hE⟩ := h
    calc (1 : ℝ) = if E j a then 1 else 0 := (if_pos hE).symm
      _ ≤ _ := single_le_sum (f := fun j => if E j a then (1 : ℝ) else 0)
        (fun j _ => by show (0 : ℝ) ≤ (if E j a then 1 else 0); split_ifs <;> norm_num) hj
  · rw [if_neg h]
    exact sum_nonneg fun j _ => by split_ifs <;> norm_num

end HZ
