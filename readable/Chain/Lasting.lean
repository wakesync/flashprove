-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Masks that last over stages, for soundness. -/
import Chain.Said
import Direct.BatchStages
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open KL Direct Model List
twin lastingMasks useMasks dropMasks
variable [Setting] [M : Far] {Q : Seating.V} {own : String → Own} {μ : Meanings} {o : Oracles.V} {s : Direct.State}
theorem spec_put {β} {b : β} {l : _ → _} : Spec (StateT.modifyGet fun z => (b, { z with lasting := l z })) μ o s 0 0 fun y _ _ s' => y = b ∧ s' = s :=
  fun _ h => wp_modifyGet ⟨μ, later_of .refl, { h with }, ⟨rfl, rfl⟩, fun e => ⟨⟨e.1, Iff.mp owes_of e.2⟩, trivial⟩⟩
theorem spec_lasting : Spec (lastingMasks.V Q own) μ o s 0 0 fun l _ _ s' =>
    l.length = turns + 1 ∧ ∀ q ∈ l, q.1.Picks ∧ Even q.1.key ∧ s'.Fixed q.1.key := fun r h => by
  delta lastingMasks.V; rw [mapIdxM_eq]
  refine wp_mono (wp_mapM (fun done l p => ∃ μ', o.Later μ s μ' p.1 p.2 ∧ p.1.Fine μ' p.2 ∧ (l.length = done.length ∧
    ∀ q ∈ l, q.1.Picks ∧ Even q.1.key ∧ p.2.Fixed q.1.key) ∧ (p.1.Holds μ' p.2 (r + 0) → o.Holds μ s (r + 0))) ⟨μ, later_refl, h, ⟨rfl, nofun⟩, id⟩ ?_)
    fun _ _ ⟨μ', a, b, c, d⟩ => ⟨μ', a, b, by simpa using c, fun e => ⟨d e, trivial⟩⟩
  rintro _ _ _ _ ⟨o, s⟩ - ⟨μ, a, h, ⟨n, all⟩, d⟩
  refine wp_bind (spec_seal.use r h fun x μ' o' s' a' h' q d' => wp_bind (wp_get (wp_elim (fun _ => wp_lift wp_fail) fun p m => ?_)))
  refine spec_put.use r h' ?_
  rintro _ _ _ _ a'' h'' ⟨rfl, rfl⟩ d''
  exact ⟨_, later_trans a (later_trans a' a''), h'', ⟨by simp [n], forall_mem_append.2 ⟨fun z u => (all z u).imp_right (.imp_right (a'.keeps _ · |>.1)),
    forall_mem_singleton.2 ⟨q.1, of_decide_eq_true (find?_some m :) ▸ (h'.pools p (mem_of_find?_eq_some m)).2.1, q.2⟩⟩⟩, fun e => d (d' (d'' e).1).1⟩
theorem spec_useMasks {x} : Spec (useMasks.V x) μ o s 0 0 fun y _ _ s' => y = x.1 ∧ s' = s :=
  fun r h => wp_bind (wp_get (wp_bind (wp_lift (wp_require fun _ => spec_put r h))))
theorem spec_dropMasks : Spec dropMasks.V μ o s 0 0 fun _ _ _ s' => s' = s := spec_put.mono fun _ _ _ _ _ _ => And.right
end Readable.Chain
