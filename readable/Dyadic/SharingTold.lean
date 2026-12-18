-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What outputs say if requests share slots. -/
import Dyadic.Sharing
import Dyadic.HeadOutputs
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Model Model Function
open Finset hiding card
open Ends.Model (power)
variable [Setting] [Booked] [M : Bfloat]
section
variable (o : Output.V) (L : Starts) (θ : Tabs F) (own : String → Values) (ξ : Place)
/-- 1 if the holder's request begins at span i of the slot. -/
def _root_.Readable.Direct.Dy.Model.Output.V.begins (i : ℕ) : F := own o.holder [M.cards * M.spans * (o.first + ξ o.slots) + (M.spans * ξ card + i)]
/-- 1 on the spans whose values the holder reads: all of its request's, or the first. -/
def _root_.Readable.Direct.Dy.Model.Output.V.reads : F :=
  o.begins own ξ (if o.groups = [] then ξ span else batch.first L (ξ card) (o.first + ξ o.slots) (ξ span))
/-- **What an output says**: on the rows of the holder's request each part is the holder's own array, which is 0 on other rows. -/
def _root_.Readable.Direct.Dy.Model.Output.V.Shared : Prop := ∀ p ∈ o.parts, ∀ η, InRange η → Vanishes (sumOn [card, o.slots] (fun ξ =>
  (if p.2.1 = 0 then sumOn (o.groups.headD [span]) else id) (fun ζ => o.reads L own ζ * p.2.2.val θ ζ) ξ -
    (∑ i ∈ range M.spans, o.begins own ξ i) * own p.1 ((o.groups.take p.2.1).map (index · ξ))) η)
def _root_.Readable.Direct.Dy.Model.Output.V.Rowed : Prop := o.Good [card] ∧ span ≠ o.slots ∧ ∀ A ∈ o.groups.head?, A = position
end
variable [S : Slotted] {L : Starts} {x : Both} {j : ℕ} {D : Dict} {η : Place} {e : Env} {o : Output.V}
theorem Match.seat (m : Match D η e) (r : (ends.row, position) ∈ D) : e ends.row / 32 = η span ∧ e ends.row % 32 = η Model.pos := by
  have : η Model.pos < 32 := m.range _ (by decide)
  rw [m.get r, position_eq, show index [span, Model.pos] η = 32 * 1 * η span + (1 * η Model.pos + 0) from rfl]; omega
variable [Mannered] (A : Shared ends L x.W)
include A
theorem val_mine (lt : j < ends.turns) (h : o.holder = "number" ∧ o.first = ends.first j ∧ o.slots = fewAxis ends j ∧ o.groups ≠ [])
    (m : Match D η e) (c : (ends.card, [card]) ∈ D) (i : (ends.its j, [fewAxis ends j]) ∈ D) :
    ((ends.row, position) ∈ D → o.reads L x.own η = (ends.mine j).val x.W e) ∧
      ∑ i ∈ range M.spans, o.begins x.own η i = (ends.picked j (.sum (ends.spanAt 64) ends.numbered)).val x.W e := by
  have s := (Ends.Model.turn_lt A.sizes.2.1 A.ok.2.2.2.1.2.2 lt m.ok).2
  have k := m.ok.update (v := ends.slot) (Nat.le_sub_one_of_lt s); have k' := (A.atRow k (p := 40) (n := 60) (a := fun _ _ => 0) (by omega)).1
  have c := m.get c; have i := m.get i
  have a : ends.cards - 1 + 1 = M.cards := Nat.sub_add_cancel A.sizes.1; have b : ends.spans - 1 + 1 = M.spans := Nat.sub_add_cancel S.spans
  rw [Ends.Model.mine, Ends.Model.picked_any s, Ends.Model.picked_any s, (A.atRow k (by omega)).2]
  simp only [Output.V.reads, Output.V.begins, h, if_false, Both.own, Ex.val_sum]
  refine ⟨fun r => ?_, by simp [Ix.val_on, a, b, c, i]⟩
  rw [sum_congr rfl fun i hi => by rw [Ex.val_mul, (A.reads (k'.update (Nat.le_of_lt_succ (mem_range.1 hi)))).1]]
  have : ends.toBatch.first L (η card) (ends.first j + η (fewAxis ends j)) (η span) < M.spans := Batch.first_le.trans_lt (m.range span S.spans)
  simp [Ix.val_on, a, b, c, i, (m.seat r).1, this]; rfl
theorem Scored.shared_iff (h : Scored ends j position o x) (lt : j < ends.turns) :
    o.Rowed ∧ (o.Shared L x.θ x.own ↔ ∀ z ∈ telling ends j, x.Zero z) := by
  refine ⟨⟨h.good lt, h.slots ▸ Name.ne _ _, by simp [h.groups]⟩, ?_⟩
  have := stands_its lt; have V : (turnDict ends j).Valid := Dict.valid _
  have mine {D η e} := val_mine (D := D) (η := η) (e := e) A lt ⟨h.holder, h.first, h.slots, by simp [h.groups]⟩
  simp only [telling, List.forall_mem_map, Output.V.Shared, h.slots, h.groups, List.headD_cons]
  have p := h.parts; have le := toldParts_le (E := ends) (j := j); generalize o.parts = l, toldParts ends j = n at p le
  induction p with
  | nil => simp
  | @cons p q _ _ r _ ih =>
    simp only [List.forall_mem_cons] at le ⊢; refine and_congr ?_ (ih le.2)
    simp only [r.1, r.2.1, toldBy, Ends.Model.told, A.packed, if_true, Both.Zero,
      show ∀ a : Spec.Ex, .sum ends.card (.sum (ends.its j) a) = a.sums [ends.card, ends.its j] from fun _ => rfl, val_sums]
    have t : turnDict ends j = [(ends.word, headLines), (ends.its j, [fewAxis ends j]), (ends.card, [card]), (ends.row, position)] := rfl
    have one {D η e} (m : Match D η e) (s : turnDict ends j ⊆ D) : o.reads L x.own η * p.2.2.val x.θ η = (ends.mine j * q.2.2).val x.W e := by
      rw [(mine m (s (by simp [t])) (s (by simp [t]))).1 (s (by simp [t])), r.2.2.2 η e (m.mono s), Ex.val_mul, Int.cast_mul]
    refine sums_iff (A := [card]) (B := [fewAxis ends j]) (D := [(ends.word, headLines), (ends.row, position)]) (V.reorder (by rw [t]; grind)) fun η e m => ?_
    have u := m.get (v := ends.row) (A := position) (by simp); have w := m.get (v := ends.word) (A := headLines) (by simp)
    rw [Ex.val_sub, Ex.val_mul, (mine m (by simp) (by simp)).2]; push_cast; congr 2
    · split
      · exact Match.sumOn (E := [(ends.row, position)]) (D := [(ends.word, headLines), (ends.its j, [fewAxis ends j]), (ends.card, [card])])
          (V.reorder (by rw [t]; grind)) (fun η e m => one m (by simp [t])) (m.mono (by simp)) |> (congrArg (sumOn · _ η) (List.append_nil _).symm).trans
      · exact one m (by simp [t])
    · obtain ⟨_, _ | _ | _ | _, _⟩ := q <;> simp [u, w, Both.own] at le ⊢
theorem reveal_shared {Y number g} (h : Is x (rowDict ends) number g) (said : Spec.Ix → Spec.Ex) (s : ∀ e, Ok e → g e = (said (.on [ends.row])).val x.W e) :
    let Q := Sharing.seating.V Y
    let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0, Q.telling * Tensor.fix.V number (position.diff Q.apart) 0)]⟩
    o.Rowed ∧ (o.Shared L x.θ x.own ↔ x.Zero (Says.unveilBy ends said)) := by
  intro Q o
  have V := Dict.valid (rowDict ends); have t : rowDict ends = [(ends.slot, [slot]), (ends.card, [card]), (ends.row, position)] := rfl
  have d : position.diff Q.apart = [Model.pos] := by rw [position_eq]; show [span, Model.pos].diff [span] = _; simp
  have a := (Has.natCast (n := 1)).mul (h.has.fix (n := 0) (A := [Model.pos]) ⟨by simp, Names.bare, by simp; decide⟩)
  have U : Dict.Valid [(ends.card, [card]), (ends.slot, [slot])] := (V.sub (by simp [t])).reorder (.swap ..)
  refine ⟨⟨⟨List.forall_mem_singleton.2 ⟨d ▸ a.1, le_rfl⟩, by simp [o], (U.reorder (.swap ..)).axes, by simp [o, slot, axis, Outline.slots]⟩, Name.ne span slot, nofun⟩, ?_⟩
  simp only [Output.V.Shared, o, d, List.forall_mem_singleton, if_true, Says.unveilBy, A.packed, Both.Zero,
    show ∀ a : Spec.Ex, .sum ends.card (.sum ends.slot a) = a.sums [ends.card, ends.slot] from fun _ => rfl, val_sums]
  refine sums_iff (A := [card]) (B := [slot]) (D := []) U fun η e m => ?_
  have k := m.sumOn (E := [(ends.row, position)]) (V.reorder (by rw [t]; grind)) (f := fun ξ => (if ξ Model.pos = 0 then 1 else 0) *
    o.begins x.own ξ (ξ span) * (number.val x.θ ξ - x.own "verdict" [])) (g := (ends.atRow 40 60 (fun u v => Ends.Model.is v 0 *
      Ends.Model.own "reveal" [.on [ends.slot, ends.card, u]]) * (said (.on [ends.row]) - Ends.Model.own "verdict" [])).val x.W) fun ξ e m => by
    have c := m.get (v := ends.card) (A := [card]) (by simp); have i := m.get (v := ends.slot) (A := [slot]) (by simp)
    have a : ends.cards - 1 + 1 = M.cards := Nat.sub_add_cancel A.sizes.1; have b : ends.spans - 1 + 1 = M.spans := Nat.sub_add_cancel S.spans
    rw [Ex.val_mul, (A.atRow m.ok (by omega)).2, h.2 ξ e (m.mono (by simp [t])), s e m.ok]
    simp [Ix.val_on, a, b, c, i, m.seat (.head _), o, Output.V.begins, Both.own]
  refine Eq.trans ?_ k
  have c := Name.ne card span; have c' := Name.ne card Model.pos; have i := Name.ne slot span; have i' := Name.ne slot Model.pos
  simp only [Dict.axes, position_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.headD_nil, sumOn, sum_mul]
  refine (sum_sub_distrib ..).symm.trans (sum_congr rfl fun i y => ?_)
  rw [show Tensor.V.val _ (Q.telling * _) _ = _ from a.2 _ (m.range.update (mem_range.1 y))]
  simp [sumOn, Output.V.reads, Output.V.begins, o, show 0 < Model.pos.size by decide, Name.ne span Model.pos, mul_sub, *]
theorem unveil_shared (all : M.unshown = [] ∧ M.terms.prompted = none) {Y number} (h : Is x (rowDict ends) number (shownAt ends x.W)) :
    let Q := Sharing.seating.V Y
    let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0, Q.telling * Tensor.fix.V number (position.diff Q.apart) 0)]⟩
    o.Rowed ∧ (o.Shared L x.θ x.own ↔ ends.unveilRule.Hold x.W) := by
  have f : Model.bit.size = ends.flags := bit_size all.2
  have s : shown = List.range ends.flags := by rw [shown, show Outline.unshown = [] from all.1, f]; exact List.range_succ.symm
  refine (reveal_shared A h (fun r => .total ((List.range ends.flags).map fun b => power b * Says.flagAt ends b r)) fun e _ => ?_).imp_right
    (·.trans ((x.hold_iff _).trans (by simp only [Ends.Model.unveilRule, List.forall_mem_singleton]; exact and_iff_left ⟨nofun, nofun⟩)).symm)
  simp only [shownAt, s, f, Ex.val_total, List.map_map, sum_map_range]
  refine sum_congr rfl fun b m => ?_
  have := List.nodup_range.idxOf_getElem b (by simpa using m)
  simp [mem_range.1 m, List.getElem_range .. ▸ this, Says.flagAt, Says.entry, Cell.bits]
/-- The outputs of a batch whose requests share slots. -/
theorem outputs_shared {Y scored number} (h : Scores ends position scored x) (n : Is x (rowDict ends) number (toldAt ends x.W)) :
    let Q := Sharing.seating.V Y
    let all := ⟨"reveal", 0, slot, [], [("verdict", 0, Q.telling * Tensor.fix.V number (position.diff Q.apart) 0)]⟩ :: scored
    (∀ o ∈ all, o.Rowed) ∧ ((∀ o ∈ all, o.Shared L x.θ x.own) ↔ ClientsHeard ends x ∧ x.Zero (Says.unveilBy ends (saidEx ends))) := by
  have a := h.iff fun j lt o s => s.shared_iff A lt
  have b := reveal_shared (Y := Y) A n (saidEx ends) fun e _ => by rw [← toldAt_eq (Ix.val_one _), update_eq_self]
  simp only [List.forall_mem_cons]; exact ⟨⟨b.1, a.1⟩, and_comm.trans (and_congr a.2 b.2)⟩
end Readable.Direct.Dy
