-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The end of the index, for the honest prover. -/
import Direct.IndexEnd
import Direct.BooksHonest
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.IndexEnd
open Direct
variable [Setting] {A : Aim}
theorem _root_.Readable.Direct.hp_closeIndex {x : IndexState.V} {o : Oracles.V} {s L} (sure : o.Sure s L) (h : x.Fine s)
    (laid : ∀ h (D : Decoding) μ, L.Allows h D μ → x.Laid o ∧ x.Debts μ) (told : ∀ q ∈ x.signs, (∃ v, L.Settled v ∧ L.Has q.2 v) ∧
      ∃ y ∈ o.sheets[q.1.number]?, o.bounds q.1.number < y.held) :
    hp A closeIndex.V (x, o, s) L fun _ p L' => p.1 = { x with signs := none, deferred := #[] } ∧ ∃ q ∈ x.signs, ∃ o',
      Went o s L o' p.2.2 L' (fun _ => x.owed) 0 ∧ (o.Light s L o' p.2.2 L' ∧ s.pending ⊆ p.2.2.pending ∧ Alike o o') ∧ p.2.1.Sure p.2.2 L' ∧
      o'.After p.2.2 L' p.2.1 p.2.2 L' ∧ p.2.1 = { o' with sheets := o'.sheets.modify q.1.number fun y => { y with held := y.held - 1 } } := by
  let _ := A.judge
  unfold closeIndex.V; hp_step
  refine hp_elim (fun _ => by hp_step) fun ⟨sheet, signs⟩ e => ?_
  hp_step
  refine hp_wp (wp_keepInIndex fun first m shut => ?_)
  obtain ⟨k, index, a, rows, holds, agrees, is⟩ := rows_known sure (fun _ _ _ p => (laid _ _ _ p).1) shut (.planes (bySize (x.deferred.toList.map (·.A)))) first
  obtain ⟨-, -, -, picks⟩ := h.signs _ e
  obtain ⟨has, y, my, held⟩ := told _ e
  obtain ⟨_, _, f⟩ := sure.shape
  rw [k.length] at k holds ⊢
  hp_sure wp_squareSigns f.state.1 picks (h.stops _ e) 0 0
  rintro _ s₁ ⟨δ, g, zero, -⟩
  obtain ⟨a₁, b₁, d₁, e₁⟩ := sure_gains sure g
  hp_use pays_owed h e ⟨picks_linear picks, has⟩ holds agrees m (served A s k index is) o s₁ L b₁ rfl a₁
  rintro _ ⟨o₂, s₂⟩ L₂ ⟨_, ⟨w, alike⟩, rfl⟩
  hp_use hp_release w.sure fun y' m' => by have := (w.frame _ y my y' m').2.1; dsimp only at *; omega
  rintro _ ⟨o₃, _⟩ _ ⟨rfl, rfl, a₃, b₃, e₃⟩
  refine ⟨rfl, _, e, o₂, .trans ⟨a₁, b₁, d₁, fun _ _ μ p _ _ u => (holds_gains (sure.fine _ _ _ p).1 g).2 ?_⟩ w,
    ⟨light_trans e₁ alike.1, g.pending ▸ alike.2.1, alike.2.2⟩, a₃, b₃, e₃⟩
  rwa [zero μ (by simpa only [IndexState.V.σ, e, Option.elim] using (laid _ _ _ p).2 (by simp [e])), add_zero]
end Readable.IndexEnd
