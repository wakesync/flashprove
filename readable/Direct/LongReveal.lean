-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The bits of a long request are told by its first card. -/
import Direct.LongSeated
import Direct.OutputWhole
import Direct.Head
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Long Function
open Finset hiding card
variable [Setting] [M : Outline] {E : Ends.Model} [X : EndsFit E] [T : OnCards E] {x : Both} {g : Env → ℤ} {Q : Seating.V}
theorem SpreadOn.whole (q : SpreadOn E Q) : Seating.Whole Q :=
  ⟨q.axes.2.2.1, q.axes.2.2.2, .inr q.axes.1, fun _ _ _ _ => (q.received ..).trans (if_pos q.axes.1).symm⟩
variable [Booked] [Lined] [Mannered] [Topped E]
theorem SpreadOn.said (q : SpreadOn E Q) {number} (h : Is x (rowDict E) number g) (said : Spec.Ix → Spec.Ex)
    (s : ∀ e, Ok e → g (update e E.row 0) = (said (.num 0)).val x.W e) :
    let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0, Q.telling * Tensor.fix.V number (position.diff Q.apart) 0)]⟩
    o.Good [] ∧ (o.True [] x.θ x.own ↔ x.Zero (Says.unveilBy E said)) := by
  have c : Dict.Clear ([] ++ rowDict E) := Dict.clear _
  have U := c.1.reorder rows_first.symm; have V := U.proper; have far := List.nodup_cons.1 V.1
  rw [q.axes.2.2.1, List.diff_nil]
  have H := (q.telling x.θ).mul (h.has.fix (n := 0) ⟨far.2, fun a m => V.2.1 a (.tail _ m), fun a m => V.2.2 a (.tail _ m)⟩)
  have k := fun a => reveal_iff (E := E) (x := x) (a := a) (g := (said (.num 0)).val x.W); rw [T.cardAxes] at k
  refine (k _ (.of (H.summed (A := [card]) (by simp) Names.bare) fun η e m => ?_) H.1).imp_right (·.trans ?_)
  · obtain ⟨e', m'⟩ : ∃ k, Match ([] ++ rowDict E) η (update e E.row k) :=
      ⟨_, (Match.cons (D := besides E []) m U m.range fun _ _ => rfl).mono rows_first.subset⟩
    refine sumOn_at (k := 0) (by simp) m.range (by simpa using V.2.2 _ (.head _)) fun ξ r u => ?_
    rw [index_one]; split; swap; · simp
    rw [one_mul]; refine sumOn_at (k := 0) far.2 r ((Nat.zero_le _).trans_lt (T.positions ▸ m'.spread.2)) fun ζ t w => ?_
    split; swap; · rfl
    rw [((Near.step c ⟨m.range, fun _ _ => rfl⟩ r u fun a k => .inl (by simp_all)).step c t w fun a k => .inl (.tail _ k)).val c m' h, w _ far.1, ← s e m.ok]
    simp [*]
  · simp [Says.unveilBy, T.flat, Both.Zero, summed]
theorem SpreadOn.reveal (q : SpreadOn E Q) (all : M.unshown = [] ∧ M.terms.prompted = none) {number}
    (h : Is x (rowDict E) number (shownAt E x.W)) :
    let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0, Q.telling * Tensor.fix.V number (position.diff Q.apart) 0)]⟩
    o.Good [] ∧ (o.True [] x.θ x.own ↔ E.unveilRule.Hold x.W) := by
  have f : Model.bit.size = E.flags := bit_size all.2
  have s : shown = List.range E.flags := by rw [shown, show Outline.unshown = [] from all.1, f]; exact List.range_succ.symm
  refine (q.said h (fun r => .total ((List.range E.flags).map fun b => Ends.Model.power b * Says.flagAt E b r)) fun e _ => ?_).imp_right
    (·.trans ((x.hold_iff _).trans (by simp only [Ends.Model.unveilRule, List.forall_mem_singleton]; exact and_iff_left ⟨nofun, nofun⟩)).symm)
  simp only [shownAt, s, f, Ex.val_total, List.map_map, sum_map_range]
  refine sum_congr rfl fun b m => ?_
  have := List.nodup_range.idxOf_getElem b (by simpa using m)
  simp [mem_range.1 m, List.getElem_range .. ▸ this, Says.flagAt, Says.entry, Cell.bits]
end Readable.Direct
