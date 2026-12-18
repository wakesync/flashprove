-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From the delegation to the end of a program. -/
import Direct.Ground
import Direct.Circuit
import Direct.Last
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open Stand
variable [Setting] {β : Type} {μ μ' : Meanings} {i : IndexState.V} {o o' : Oracles.V} {s s' : State} {file masks : ℕ}
  {k : Unit → StateT IndexState.V OV β} {Q : β → IndexState.V × Oracles.V × State → Prop}
def RowsRight (μ : Meanings) (o : Oracles.V) : Prop := ∀ z ∈ o.stack, ∀ row < z.oracle.rows, z.Right μ o.tie row
variable (fine : o.Fine μ s)
include fine
theorem RowsRight.back (l : o.Later μ s μ' o' s') (h : RowsRight μ' o') : RowsRight μ o := fun z m row lt => by
  obtain ⟨y, n, e⟩ := Array.mem_map.1 (l.stack ▸ Array.mem_map_of_mem m)
  have e : y.oracle = z.oracle := congrArg (·.1) e
  obtain ⟨a, b⟩ := h y n row (e ▸ lt)
  refine ⟨e ▸ a, fun pos x t p hp => ?_⟩
  simpa only [Tie.V.gap, e, (l.keeps _ (fine.stack.2 x t).2).2] using b (e ▸ pos) x (l.tie (Option.isSome_of_mem t) ▸ t) p hp
variable (laid : IFine i μ o s) (h : ∀ p, Indexing μ i o s 0 → RowsRight μ o → wp (k ()) p Q)
include laid h
/-- **The end**: the claim of I holds, and the rows of all stacks are right. -/
theorem wp_groundEnding {words} (held : ∀ q ∈ words, HasWords o q.2 q.1 := by nofun) :
    wp (delegate.V file words >>= fun _ => StateT.lift openAll.V >>= k) (i, o, s) Q :=
  wp_then (wp_delegate fine laid.2 0 held) fun _ ⟨_, _, _⟩ ⟨_, l, f, _, e⟩ => wp_bind (wp_lift (wp_mono (wp_openAll f) fun _ _ u =>
    h _ (e u.1) (.back fine l u.2)))
omit h in
/-- A flush ahead of it. -/
theorem wp_flushI : wp (flush.V false masks false) (o, s) fun _ p => ∃ μ', p.1.Fine μ' p.2 ∧ IFine i μ' p.1 p.2 ∧
    (Indexing μ' i p.1 p.2 0 → Indexing μ i o s 0) ∧ (RowsRight μ' p.1 → RowsRight μ o) ∧ ∀ k w, HasWords o k w → HasWords p.1 k w :=
  spec_flush.use (0 + Iowed i μ) fine fun _ _ _ _ l f _ e => let ⟨a, b, d, _⟩ := index_stable laid l.keeps l.stack
    ⟨_, f, a, fun x => ⟨by simpa using (e (by simpa [b] using x.1)).1, d.1 x.2⟩, .back fine l, fun _ _ => (·.later l.stack)⟩
end Readable.Direct
