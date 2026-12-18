-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowWideRanges.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowWideValues
/-! The ranges of the wide family, and its constant channels. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Allow.WideEq
open KL KL.Spec KL.Ints KL.Broad Finset Function Allow.WideRooms
open KL.Nemotron (each vals_each update_other)
open Llama (pA cA member position)
open Sized (channel dense group told capped model)
open KL.Wide (yA partner apart keysApart)
open Conditions (Everywhere HasBits Unsigned IsSingle innerOver productBound HasRadius ActivationFits SmallCoefficients NormTakes)
open Allow.WideShared (FitAt single_word told_iff holds_iff ev_nil ev_cons innerG Gauged)
attribute [local instance] Llama.Dial.plain
variable [Reach] [Menu.Depth] {U : World} {i : ℕ} {e : Env}
abbrev Four (w : Layer) : Prop := ∀ x ∈ [("outer_eps", 90), ("gain", 44), ("longest", 56), ("outer_floor", 34)], IsSingle w x.1 x.2
/-- The plain condition (KL/CondWide), on the tensors as the family has them. -/
def Own (T : Tensors) : Prop := ∀ i ≤ Menu.layers, let L := @view _ (shape i T) T i; Four L.w ∧ if i = 0 then L.AllowedStart else L.Allowed
macro "lists" "[" l:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, List.map_append, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, String.reduceAppend, $l,*] $[$loc]?)
theorem half_iff {w : Layer} {half} {us : List Var} {g : Var} : (∀ r ∈ @Broad.halfRanges rooms half us g, r.Holds w) ↔ Conditions.Wide.NeuronsInRange w half (us.map (·.top + 1)) (g.top + 1) := by
  lists [Broad.halfRanges, Broad.bytes, Broad.words, curveRanges, holds_iff, Conditions.NeuronsInRange, HasBits, Unsigned, String.append_assoc]
  norm_num; tauto
theorem spans_pos : 0 < Reach.spans := by rcases Reach.is with p | p <;> omega
theorem apart_size : (apart Reach.spans).top + 1 = Reach.spans := Nat.sub_add_cancel spans_pos
theorem position_size : position.top + 1 = Conditions.hiddenPositions Reach.long := by
  rw [Allow.ClassKind.positions_eq]; exact Nat.sub_add_cancel (by have := spans_pos; omega)
theorem range_iff {w : Layer} : (Singles w (i + 1) ∧ ∀ r ∈ @ranges _ (i + 1) rooms, r.Holds w) ↔ Four w ∧ Conditions.Wide.LayerInRange (Conditions.hiddenPositions Reach.long) w := by
  rw [Singles, Broad.singles, if_neg (Nat.succ_ne_zero i), List.forall_mem_append, and_assoc, Conditions.Wide.LayerInRange]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [Broad.ranges, if_neg (Nat.succ_ne_zero i), List.forall_mem_append, List.forall_mem_append, half_iff, half_iff, and_assoc, ← and_assoc (c := Conditions.Wide.NeuronsInRange w "" [] 256 ∧ _)]
  refine and_congr ?_ Iff.rfl
  lists [Broad.bytes, Broad.words, holds_iff, HasBits, Unsigned, and_assoc, Allow.ClassKind.spans_eq, apart_size]
  norm_num; tauto
theorem start_iff {w : Layer} : (∀ r ∈ @ranges _ 0 rooms, r.Holds w) ↔ HasBits 14 [Conditions.hiddenPositions Reach.long, 2, 2, 64] (w "words/cos") ∧ HasBits 14 [Conditions.hiddenPositions Reach.long, 2, 2, 64] (w "words/sin") ∧ Unsigned 14 [2] (w "words/roots") ∧ Unsigned 1 [16] (w "words/last") := by
  lists [Broad.ranges, if_true, Broad.bytes, Broad.words, holds_iff, HasBits, Unsigned, position_size]
  norm_num
theorem firsts_iff [Z : Shape] {w : Layer} : (∀ r ∈ Broad.firsts, r.Holds w) ↔ ∀ h < Z.p + 1, ∀ y < 2, ∀ name ∈ ["first_k", "first_v"], HasBits 23 [2, 64] (w name <| h :: y :: ·) := by
  lists [Broad.firsts, holds_iff, HasBits, ev_cons, ev_nil]
  exact ⟨fun k h hh y hy => ⟨k.1 h hh y hy, k.2 h hh y hy⟩, fun k => ⟨fun h hh y hy => (k h hh y hy).1, fun h hh y hy => (k h hh y hy).2⟩⟩
theorem val_ties (T : family.Tidy U.weights) (he : Ok e) : (tieZeros 0).map (·.val U e) =
    [U.weights 0 "live/last" [512 * e Broad.run + (32 * e piece + e Wide.lane)] - if e piece = 15 then U.weights 0 "words/last" [e Broad.run] else 0,
     U.weights 0 "mask/wide/family" [0] * (∑ r ∈ range (Menu.width U.weights / 512), U.weights 0 "words/last" [r] - 1)] := by
  have a : e piece ≤ 15 := he _; have b : e Wide.lane ≤ 31 := he _
  have le : Menu.width U.weights ≤ 8192 := (card_filter_le _ _).trans (card_range _).le
  have d : 512 ∣ Menu.width U.weights := T.width.1.1
  have m : ∀ j ≤ 8191, U Menu.wide.name [j] = if j < Menu.width U.weights then 1 else 0 := T.width.1.2
  generalize Menu.width U.weights = n at *
  have s : ∑ r ∈ range 16, U Menu.wide.name [512 * r + (32 * e piece + e Wide.lane)] * U.weights 0 "words/last" [r] = ∑ r ∈ range (n / 512), U.weights 0 "words/last" [r] := by
    rw [← sum_subset (range_subset_range.2 (by omega : n / 512 ≤ 16))]
    · exact sum_congr rfl fun r k => by have := mem_range.1 k; rw [m _ (by omega), if_pos (by omega), one_mul]
    · intro r k l; rw [mem_range] at k l; rw [m _ (by omega), if_neg (by omega), zero_mul]
  have leaf (x : Nm) ixs e : (Ex.leaf x ixs).val U e = U x (vals e ixs) := rfl
  rw [← s]; simp [tieZeros, ties, wordAt, Ix.val, awake, val_lit, Ex.val_sum, leaf]
end Allow.WideEq
