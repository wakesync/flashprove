-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A sheet is let go between stages. -/
import Chain.Between
import Chain.BetweenHonest
noncomputable section
namespace Readable.Direct
open Stand
attribute [local instance] strictWalk
theorem AtRest.letGo [Setting] [Unclassed] {lo K γ s d w} (h : AtRest lo K γ s d w) {z r} : wp (Sheet.letGo.V z) w.2 fun _ u => u.b = w.2.b ∧ u.d = w.2.d ∧
    γ.Step w r γ (w.1, u) r ∧ AtRest lo K γ s d (w.1, u) := by
  obtain ⟨S, b, q, i, o, t⟩ := w
  unfold Sheet.letGo.V; wp_steps
  refine wp_state_of fun _ _ _ => ?_; wp_steps
  refine spec_release.use (γ.rider (S, b, q, i, o, t) r) h.fine.low.o ?_
  rintro _ _ o' _ l f ⟨rfl, rfl, -⟩ e
  have k := h.fine.stepO l l.keeps f e; simp only [Pi.zero_apply, add_zero] at k
  exact ⟨rfl, rfl, k, h.later k.later k.fine .refl h.terms h.alone h.reads fun _ _ m => .inr ⟨_, m⟩⟩
end Readable.Direct
