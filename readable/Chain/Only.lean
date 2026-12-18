-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps that open row values on one table at most. -/
import Chain.Net
import Direct.HonestLogic
import Direct.StageReduce
noncomputable section
open scoped Classical
namespace Readable.Direct
open Layer Chain
variable [Setting] [Unclassed] {α β : Type} {id : ℕ → Prop} {m : SV β} {w : All}
def All.But (w : All) (id : ℕ → Prop) (w' : All) : Prop := w'.2.d = w.2.d ∧ w'.1.onU = w.1.onU ∧ ∀ i y, w'.1.Has i y → id i ∨ w.1.Has i y
def OnlyAt (id : ℕ → Prop) (m : SV β) : Prop := ∀ (w : All) k k', (∀ b w', w.But id w' → k b w' = k' b w') → run m k w = run m k' w
namespace OnlyAt
theorem wpg [Judge] (h : OnlyAt id m) {L Q} (g : wpg m w L Q) : Direct.wpg m w L fun b w' L' => Q b w' L' ∧ w.But id w' := fun k a =>
  h w (fun b w' => if w.But id w' then k b w' else .fail) k (fun _ _ e => if_pos e) ▸ g _ fun _ _ _ q => holds_ite fun e => a _ _ _ ⟨q, e⟩
theorem wp [Judge] (h : OnlyAt id m) {Q} (g : wp m w Q) : Direct.wp m w fun b w' => Q b w' ∧ w.But id w' :=
  wp_wpg fun _ => hp_mono (h.wpg (hp_of g fun _ _ => And.intro rfl)) fun _ _ _ => and_assoc.1
theorem pure {b : β} : OnlyAt id (pure b) := fun _ _ _ e => by rw [run_pure, run_pure, e _ _ ⟨rfl, rfl, fun _ _ => .inr⟩]
theorem bind {f : β → SV α} (h : OnlyAt id m) (g : ∀ b, OnlyAt id (f b)) : OnlyAt id (m >>= f) := fun w _ _ e => by
  rw [run_bind, run_bind]
  exact h _ _ _ fun b _ u => g b _ _ _ fun _ _ v => e _ _ ⟨v.1.trans u.1, v.2.1.trans u.2.1, fun i y a => (v.2.2 i y a).elim .inl (u.2.2 i y)⟩
theorem under {m : OV β} : OnlyAt id (fromO m) := fun w _ _ e =>
  congrArg (run m · w.2.2.2.2) (funext₂ fun b p => e b (w.withO p.1 p.2) ⟨rfl, rfl, fun _ _ => .inr⟩)
theorem rows {t p q} (h : id t.id) : OnlyAt id (rowValues.V t p q) := bind under fun _ => bind (fun _ _ _ e =>
  e _ _ ⟨rfl, rfl, fun _ _ a => (has_kept.1 a).symm.imp_left (by rintro ⟨rfl, -⟩; exact h)⟩) fun _ => pure
theorem join [Far] {S T u} : OnlyAt (· = S.table.id) (Sums.join.V S T u) := by
  unfold Sums.join.V; simp only [List.forIn_cons, List.forIn_nil]
  iterate 4 refine bind under fun _ => ?_
  refine bind under ?_; rintro ⟨_, _ | ⟨_, _ | _⟩, _⟩ <;> dsimp only
  all_goals repeat' first | with_reducible first | refine bind ?_ fun _ => ?_ | exact pure | exact under | exact rows rfl | split
end OnlyAt
end Readable.Direct
