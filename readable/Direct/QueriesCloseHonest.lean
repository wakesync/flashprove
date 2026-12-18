-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The deferred terms close, for the honest prover. -/
import Direct.QueriesClose
import Direct.HonestMove
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct.Deferred
open Sumcheck
variable [Setting] {A : Aim} {x : QueryState.V} {o : Oracles.V} {s : State} {L : Ledger} {k : ℕ}
theorem serves_moving {ss Y} : Serves A (moving ss Y) o s L (fun _ _ => valueAll ss Y) (fun out _ _ => owedAll ss Y out.left)
    fun out o' s' L' => Still o o' ∧ (o.Light s L o' s' L' ∧ s.pending ⊆ s'.pending) ∧ Moved ss out.point out.left := serves_of fun h => by
  let _ := A.judge
  obtain ⟨u, v, f, l⟩ := sure_keeps (f := shown Y) h fun _ _ ne => Function.update_of_ne ne ..
  have e n i g : (L.think (shown Y)).mind.operand n i g = Y n i := by simp [Ledger.think, Mind.operand, Mind.operands]
  refine hp_bind (hp_lift (hp_ghost ((serves_move fun _ _ _ _ _ _ _ _ _ => by rw [e, e]).use u fun out o' s' L' w ⟨q, g, _, m⟩ =>
    ⟨(went_ledger ⟨u, v, f⟩).trans ?_, q, ⟨light_trans l g.light, g.pending⟩, m⟩)))
  simpa only [e] using w
/-- **The closing is complete, and hides.** -/
theorem serves_closeTerms (h : x.Ok) : Serves A (closeTerms.V x.queries x.deferred.toList k) o s L (fun _ _ => x.waiting) (fun r _ _ => due x.queries r)
    fun r o' s' L' => Due x.queries r ∧ Still o o' ∧ o.Light s L o' s' L' ∧ s.pending ⊆ s'.pending := serves_of fun sure => by
  let _ := A.judge
  obtain ⟨P, S, S', Y, Y', K, R, e, first, second, last⟩ := closeTerms_eq k h.queries fun y m => h.deferred y (Array.mem_toList_iff.1 m)
  rw [e]
  refine hp_bind (hp_lift (hp_wp (wp_require fun p => hp_bind (serves_moving.use sure fun a o₁ s₁ L₁ w₁ ⟨q₁, l₁, m₁⟩ =>
    hp_bind (serves_moving.use w₁.sure fun b o₂ s₂ L₂ w₂ ⟨q₂, l₂, m₂⟩ => ?_)))))
  obtain ⟨_, _, fine⟩ := w₂.sure.shape
  simp only [second p a m₁, first, (last p a b).2 m₂] at w₁ w₂
  exact hp_bind (hp_lift (hp_of (wp_addKnown fine.state.1) fun _ s₃ g => hp_pure ⟨w₁.trans (w₂.trans { went_gains w₂.sure g with
    holds h D μ u _ r k := (holds_gains (w₂.sure.fine _ _ _ u).1 g).2 (by rwa [add_assoc]) }), (last p a b).1, still_trans q₁ q₂,
    light_trans l₁.1 (light_trans l₂.1 (sure_gains w₂.sure g).2.2.2), g.pending ▸ fun _ m => l₂.2 (l₁.2 m)⟩))
end Readable.Direct.Deferred
