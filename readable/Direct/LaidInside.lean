-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The layout reads only rows and columns of the committed matrices. -/
import Direct.LaidGuard
namespace Readable
open KL Bridge Model
theorem Spot.inside {x : Spot} {cards run a b} (h : x.fits cards run) (room : cards * x.limb.prod * run ≤ a + 1 ∧ x.kept.first + cards * x.kept.rows ≤ b + 1) : (x.entry cards run).inside [a, b] := by
  obtain ⟨⟨u, -⟩, -, -, v, le, -, w⟩ := «where» h (volume_pos _)
  obtain ⟨⟨all, -⟩, ⟨pos, -⟩, -, -, own, raw⟩ := of_decide_eq_true h
  simp only [List.mem_append, not_or] at pos; obtain ⟨pos, some⟩ := pos
  have l := (KL.radix_lt (e := Var.top) (fun _ => le_rfl) x.limbs).trans_eq (vars_volume _ _ some)
  have c := (KL.radix_lt (e := Var.top) (fun _ => le_rfl) x.entries).trans_eq (vars_volume _ _ pos.2)
  have d (f : 0 < x.form) : (radix x.head).val Var.top < cards := (KL.radix_lt (fun _ => le_rfl) x.head).trans_eq <|
    (vars_volume _ _ (mt List.mem_of_mem_take pos.1)).trans (by have := own f; revert this; cases x.rows <;> simp)
  have q := Nat.pos_of_mul_pos_left (v.trans_le' (Nat.zero_le _)); have r := Nat.pos_of_mul_pos_left (w.trans_le' (Nat.zero_le _))
  have col {i j} (y : i < cards) (z : j < x.kept.parts[x.kept.tensors[x.number]!.part]!.2) :
      run * (x.limb.prod * i + (radix x.limbs).val Var.top) + j ≤ a := Nat.le_of_lt_succ ((below (below y l) (z.trans_le le)).trans_le room.1)
  have row : x.kept.first + cards * (x.kept.rows - 1) + (cards - 1) ≤ b := by
    have := below (Nat.sub_one_lt r.ne') (Nat.sub_one_lt (Nat.ne_zero_of_lt u)); rw [mul_comm x.kept.rows] at this; omega
  refine decide_eq_true ⟨(all ▸ x.nodup :), List.forall_mem_singleton.2 ?_⟩
  unfold term; dsimp only
  split <;> simp only [List.forall_mem_cons, Head.ids, true_or, true_and, inShape, List.map, Aff.most, val_add, val_mul, val_var, val_num, row, List.forall₂_cons, List.forall₂_nil_left_iff, and_true, decide_eq_true_eq] <;>
    refine ⟨.inr (col ?_ ?_), nofun⟩
  all_goals first | exact Nat.sub_one_lt q.ne' | exact Nat.sub_one_lt (Nat.ne_zero_of_lt u) | exact d (by omega) | skip
  all_goals rename_i y z; have : x.form ≠ 0 := y; have : x.form ≠ 1 := z
  exacts [d (by omega), (raw (by omega)).2.2 ▸ c]
theorem Laying.inside {names filed layout limb cards run rows E a b} (h : Laying names filed layout limb cards run E) (fit : Fitting names filed layout limb cards run rows)
    (room : cards * limb.prod * run ≤ a + 1 ∧ rows ≤ b + 1) : ∀ x ∈ E, x.inside [a, b] := fun x u => by
  obtain ⟨q, m, rfl⟩ := h.mem u
  exact Spot.inside (fit.fits q m) ⟨(spotsOf_named m).2 ▸ room.1, (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true fit.apart).1 _ (List.mem_map_of_mem m))).trans room.2⟩
theorem modelLaid_inside [M : Model] (fit : modelFits) {a b} (room : M.rowLength ≤ a + 1 ∧ M.cards * modelFrame.rows.sum ≤ b + 1) : ∀ x ∈ modelLaid, x.inside [a, b] :=
  model_laying.inside (model_fitting fit) ⟨by simpa using (Nat.mul_div_le ..).trans room.1, room.2⟩
theorem guardLaid_inside [Outline] (fit : guardFits) {a b} (room : 2 ^ 23 ≤ a + 1 ∧ 8 * guardLayout.rows ≤ b + 1) : ∀ x ∈ guardLaid, x.inside [a, b] := by
  obtain ⟨⟨f, -⟩, ⟨c, -⟩, ⟨first, -⟩, -⟩ := of_decide_eq_true fit
  rw [guardLaid, c]; refine List.forall_mem_map.2 fun x m => Spot.inside (List.all_eq_true.1 f x m) ?_
  simp only [guardSpots, rawSpots, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> exact ⟨by simpa [spot, rawSpot] using room.1, by simpa only [spot, rawSpot, rows_eq fit, first, zero_add] using room.2⟩
namespace Laying
variable [Outline] {names filed layout limb cards run rows E} (h : Laying names filed layout limb cards run E)
include h
theorem guard_leaf : ∀ x ∈ E ++ guardLaid, x.n.kind = .guard → ∀ t ∈ x.body, ∃ f ∈ t.fs, f.1 = .leaf guardWts := fun x m k => by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 ((List.mem_append.1 m).resolve_left fun m => by simp [(h.named m).1] at k)
  refine List.forall_mem_singleton.2 ?_
  unfold Spot.term; dsimp only; split <;> simp [show y.name.kind = _ from k]
variable (fit : Fitting names filed layout limb cards run rows)
include fit
theorem nodup : ((E ++ guardLaid).map (·.n)).Nodup := by
  rw [List.map_append]
  refine List.nodup_append.2 ⟨(h.perm.map _).nodup_iff.2 ?_, by simp [guardLaid, guardSpots, rawSpots, rawSpot, spot, Spot.entry], List.forall_mem_map.2 fun x m => List.forall_mem_map.2 fun y k e => ?_⟩
  · rw [List.map_map]; exact List.pairwise_map.2 ((of_decide_eq_true fit.apart).2.imp And.left)
  · simpa [e, guardLaid_kind y k] using (h.named m).1
theorem axes (all : filed.length ≤ layout.length) : ∀ q ∈ names, ∃ x ∈ freed (E ++ guardLaid), x.n = q.2.1 ∧ KL.tops x.axes = tops q.2.2 := fun q m => by
  obtain ⟨f, o, a, x, b, e⟩ := fit.found rfl m
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem a; obtain ⟨j, b⟩ := List.getElem?_of_mem b
  have s : (x.name, { spot q.2.1 x q.2.2 layout[i] j with limb }) ∈ spotsOf names filed layout limb := List.mem_flatMap.2 ⟨(filed[i], layout[i]), List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some]),
    List.mem_filterMap.2 ⟨(x, j), List.mem_zipIdx_iff_getElem?.2 b, by simp only [e, f]; rfl⟩⟩
  exact ⟨_, List.mem_filter.2 ⟨List.mem_append_left _ (h.perm.mem_iff.2 (List.mem_map_of_mem (List.mem_map_of_mem s))), decide_eq_true ⟨(h.kinds q m).1, (h.kinds q m).2.1⟩⟩, rfl, entry_axes (fit.fits _ s)⟩
/-- Each tensor reads within the matrix of its kind. -/
theorem snug (guard : guardFits) {a b c d} (room : cards * limb.prod * run ≤ a + 1 ∧ rows ≤ b + 1) (space : 2 ^ 23 ≤ c + 1 ∧ 8 * guardLayout.rows ≤ d + 1) :
    ∀ l ∈ [E ++ guardLaid], ∀ x ∈ l, (x.n.kind = .weight → x.inside [a, b]) ∧ (x.n.kind = .guard → x.inside [c, d]) :=
  List.forall_mem_singleton.2 (List.forall_mem_append.2 ⟨fun x m => ⟨fun _ => h.inside fit room x m, by simp [(h.named m).1]⟩,
    fun x m => ⟨by simp [guardLaid_kind x m], fun _ => guardLaid_inside guard space x m⟩⟩)
end Laying
theorem guardFrame_rows [Outline] : guardFrame.rows.sum = guardLayout.rows := by simp [guardFrame, frameOf, List.sortBy]
variable [M : Model] (fit : modelFits)
include fit
theorem model_axes : ∀ q ∈ weightNames, ∃ x ∈ freed (modelLaid ++ guardLaid), x.n = q.2.1 ∧ KL.tops x.axes = tops q.2.2 :=
  model_laying.axes (model_fitting fit) (by simpa [outline, modelLayout, layOracles] using (congrArg List.length (of_decide_eq_true fit).2.1.1).ge)
theorem model_snug (guard : guardFits) {a b c d} (room : M.rowLength ≤ a + 1 ∧ M.cards * modelFrame.rows.sum ≤ b + 1) (space : 2 ^ 23 ≤ c + 1 ∧ 8 * guardLayout.rows ≤ d + 1) :
    ∀ l ∈ laidOut.laid, ∀ x ∈ l, (x.n.kind = .weight → x.inside [a, b]) ∧ (x.n.kind = .guard → x.inside [c, d]) :=
  model_laying.snug (model_fitting fit) guard ⟨by simpa using (Nat.mul_div_le ..).trans room.1, room.2⟩ space
end Readable
