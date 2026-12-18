-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.ExtraSlotsIdle

/-! Slots that are opened from the log. -/

open scoped Classical
namespace Proofs.Extra.Idle
open Statements

theorem twice {α β γ : Type} : ∀ l : List ((α ⊕ β) ⊕ γ), l.countP (· ∉ (Set.range (Sum.inl ∘ Sum.inl))ᶜ) = ((l.filterMap Sum.getLeft?).filterMap Sum.getLeft?).length
  | [] => rfl
  | .inl (.inl _) :: l => by rw [List.countP_cons_of_pos (by simp), twice l]; rfl
  | .inl (.inr _) :: l => by rw [List.countP_cons_of_neg (by simp), twice l]; rfl
  | .inr _ :: l => by rw [List.countP_cons_of_neg (by simp), twice l]; rfl

theorem _root_.Proved.openingNeedsNoQueries : delta% Statements.Goal.openingNeedsNoQueries := by
  intro D I valid H bound own t
  refine ⟨?_, ?_⟩
  · rintro keys s ((y | y) | y) i u
    exacts [(i ⟨y, rfl⟩).elim, trivial, trivial]
  · rintro x l y n u a
    obtain ⟨y, rfl⟩ := not_not.1 n
    exact ENat.coe_lt_coe.2 (by convert (twice l).trans_lt a.1)

end Proofs.Extra.Idle
