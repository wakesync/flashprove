-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of the column queries. -/
import Direct.QueryPoint
import Direct.QueryFold
import Direct.HonestLogic
noncomputable section
namespace Readable.Direct
variable [Setting] {x : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {f : Folded.V} {L g widest last}
theorem hp_queryColumns (fine : x.Fine s) (lies : f.Lies L) (fixed : f.u.key % 2 = 0 ∧ s.Fixed f.u.key) {A K} :
    hp A (queryColumns.V f g widest last) (x, i, o, s) K fun all r K' =>
    ∃ q s', r = (x.with q, i, o, s') ∧ AfterQueries x s f g last q all s' ∧ K' = K.think (Mind.copies q all) := by
  letI := A.judge
  unfold queryColumns.V
  hp_sure wp_drawOffsets fine lies fixed fun _ _ => True; rintro q _ ⟨u, b, rfl, h, -⟩
  hp_sure wp_copiesOf fun t m => (lies.plain t m).2; rintro all _ ⟨n, le, rfl, k⟩
  hp_step; exact ⟨q, _, rfl, ⟨n, u, b, rfl, le, h, k⟩, rfl⟩
variable {q : Queries.V} {all : List Copy.V} {m : Mind} {K : Ledger}
theorem copies_other {id} (h : ∀ c ∈ all, c.whole.id ≠ id) : (Mind.copies q all m).get "table" id = m.get "table" id := by
  simp [Mind.copies, show all.find? (·.whole.id = id) = none from List.find?_eq_none.2 (by simpa using h)]
/-- Each copy has the entries at the picked places. -/
theorem copies_is {stage low high} (new : NewCopies q.toFolded.tables q.g stage low high last all) {c} (k : c ∈ all) (h) :
    c.Is q ((Mind.copies q all m).get "table" · h) (m.get "table" · h) := copied_is (new.each c k).1 <| by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨c, k, decide_eq_true (rfl : c.whole.id = c.whole.id)⟩ : (all.find? (·.whole.id = c.whole.id)).isSome)
  obtain rfl := List.inj_on_of_nodup_map (List.pairwise_map.2 (new.apart.imp ne_of_lt)) k (List.mem_of_find?_eq_some e) (by simpa [eq_comm] using List.find?_some e)
  simp [Mind.copies, e]
theorem copies_settled (h : K.Settled fun y id => m.get "table" id y) : K.Settled fun y id => (Mind.copies q all m).get "table" id y :=
  h.map fun θ id => (all.find? (·.whole.id = id)).elim (θ id) (·.copied q θ)
end Readable.Direct
