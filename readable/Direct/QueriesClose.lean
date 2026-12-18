-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The deferred terms close. -/
import Direct.QueriesCloseSteps
import Direct.Queries
noncomputable section
namespace Readable.Direct.Deferred
open Sumcheck
variable [Setting] {x : QueryState.V} {μ : Meanings} {o o' o'' : Oracles.V} {s : State} {k : ℕ}
theorem still_trans (a : Still o o') (b : Still o' o'') : Still o o'' :=
  ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, fun i h => have e := a.2.2.2.2 i h
    (b.2.2.2.2 i (Array.getElem?_eq_some_iff.1 (e.trans (Array.getElem?_eq_getElem h))).1).trans e⟩
theorem _root_.Readable.Direct.closeQueries_eq {i} : closeQueries.V k x i =
    closeTerms.V x.queries x.deferred.toList k >>= fun r => pure ((r, { x with deferred := #[] }), i) := rfl
theorem _root_.Readable.QueryState.V.Ok.closed (h : x.Ok) :
    QueryState.V.Ok { x with deferred := #[] } ∧ QueryState.V.waiting { x with deferred := #[] } = 0 := ⟨{ h with deferred := by simp }, rfl⟩
/-- **The closing is sound.** -/
theorem spec_closeTerms (h : x.Ok) : Spec (closeTerms.V x.queries x.deferred.toList k) μ o s x.waiting (fun r _ => due x.queries r)
    fun r _ o' _ => Due x.queries r ∧ Still o o' := fun r fine => by
  obtain ⟨P, S, S', Y, Y', K, R, e, first, second, last⟩ := closeTerms_eq k h.queries fun y m => h.deferred y (Array.mem_toList_iff.1 m)
  rw [e]
  refine wp_bind (wp_lift (wp_require fun p => wp_bind (wp_bind (wp_lift (wp_ghost ((spec_move Y).use r fine fun a μ₁ o₁ s₁ l₁ f₁ ⟨q₁, _, m₁⟩ b₁ =>
    wp_bind (wp_bind (wp_lift (wp_ghost ((spec_move (Y' a)).use r f₁ fun b μ₂ o₂ s₂ l₂ f₂ ⟨q₂, _, m₂⟩ b₂ =>
    wp_bind (wp_lift (wp_mono (wp_addKnown f₂.state.1) fun _ s₃ g => wp_pure ⟨μ₂, later_trans l₁ (later_trans l₂ (fine_gains f₂ g).2),
      (fine_gains f₂ g).1, ⟨(last p a b).1, still_trans q₁ q₂⟩, fun z => ?_⟩))))))))))))
  rw [second p a m₁, first] at b₁; rw [(last p a b).2 m₂] at b₂
  exact b₁ (b₂ (by simpa [add_assoc] using (holds_gains f₂ g).1 z)).1
end Readable.Direct.Deferred
