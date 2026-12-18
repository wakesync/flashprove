-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The booked tensors are those that the layout reads off the stacks. -/
import Direct.Booking
import Direct.LaidFlat
import Direct.LaidGuard
import Protocol.Layer
namespace Readable.Direct
open KL KL.Spec Model
variable [M : Model] [Stands Ten.hA heads 12] [Stands Ten.expert (share :: expert) 15] [Stands Ten.expert (owner :: expert) 15]
theorem layer_ranges {L : Layer} {i} (h : M.settings.block i = L) (s : supported L)
    (z : ∀ q ∈ Model.halves L, NeZero q.2.groups.size) :
    (layerGroups L).map (fun q => (q.1, q.2.map Readable.volume)) ⊆ (Ten.ranges M.settings i).map fun r =>
        (r.key, r.axes.map (·.top + 1)) := by
  simp only [supported, decide_eq_true_eq, List.all_eq_true] at s
  have n (q) (m : q ∈ Model.halves L) : q.2.narrow = false := by simp [Ten.Half.narrow, (s.2.2.2.2 q m).1]
  have k (v A) {n} [x : Stands v A n] : Readable.volume A = v.top + 1 := x.size
  have half (q) (m : q ∈ Model.halves L) (g : List Axes) (vs : List Var) (e : g.map Readable.volume = vs.map (·.top + 1)) :
      (halfGroups L q.1 q.2 g).map (fun q => (q.1, q.2.map Readable.volume)) ⊆ (q.2.ranges L.code q.1 vs).map fun r =>
          (r.key, r.axes.map (·.top + 1)) := by
    have := z q m
    simp only [Ten.ranged, Ten.Half.ranges, n q m, halfGroups, neuronGroups, featureGroups, List.map, List.map_append, e,
        List.cons_append, List.nil_append,
      k Ten.channel channels, k L.code.axis ((features _).take 1), k L.code.column ((features _).drop 1),
          k q.2.axis ((neurons L _).take 2),
      k Llama.member ((neurons L _).drop 2), Bool.false_eq_true, if_false, List.cons_subset, List.mem_cons, true_or, or_true,
          List.nil_subset, and_self]
  simp only [Ten.ranges, h, s.2.1, if_true, Ten.Block.halves, layerGroups, List.map_append, List.append_subset, List.flatMap_cons]
  refine ⟨⟨fun x m => List.mem_append_left _ (List.mem_append_left _ ?_),
    fun x m => List.mem_append_right _ (List.mem_append_left _ (half _ List.mem_cons_self [] [] rfl m))⟩, fun x m => ?_⟩
  · simpa only [Ten.ranged, featureGroups, keyCuts, List.map, List.cons_append, List.nil_append, k Ten.hA heads,
        k Ten.gA [Model.query], k Llama.pA [pair],
      k Llama.cA coordinate, k Ten.channel channels, k M.settings.code.axis ((features _).take 1),
          k M.settings.code.column ((features _).drop 1)] using m
  cases r : L.router with
  | none => simp [r] at m
  | some R =>
    simp only [r, Option.toList, List.flatMap_cons, List.flatMap_nil, List.map, List.append_nil, List.mem_cons] at m ⊢
    rcases m with rfl | m
    · exact List.mem_append_left _ (List.mem_append_right _ (by rw [k Ten.expert, k Ten.channel]; exact List.mem_cons_self))
    · exact List.mem_append_right _ (List.mem_append_right _ (half ("routed_", R.half) (by simp [Model.halves, r])
          [owner :: expert] [Ten.expert]
        (congrArg ([·]) (k Ten.expert (owner :: expert))) m))
theorem booked_named (ok : M.settings.ok) (even : evenlyCut) (s : ∀ L ∈ M.settings.layers, supported L) {q} (m : q ∈ booking)
    (w : q.2.1.kind = .weight) : (q.1, q.2.1, q.2.2.map Readable.volume) ∈ weightNames := by
  obtain ⟨a, b, c, -⟩ := of_decide_eq_true even
  rcases List.mem_append.1 m with m | m
  · simp only [endBooking, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> try cases w
    · have : Readable.volume ownedLines = dims.lines := b
      simp [weightNames, this, a]
    · have x := Stands.size (v := M.settings.code.axis) (A := (features M.settings.code).take 1)
      have y := Stands.size (v := M.settings.code.column) (A := (features M.settings.code).drop 1)
      have : Readable.volume (features M.settings.code) = M.settings.code.features * M.settings.code.columns := by
        rw [← List.take_append_drop 1 (features _), volume_append, x, y]; have := Ten.Dims.sizes.1
        cases M.settings.code <;> simp [Ten.Coding.features, Ten.Coding.columns] <;> omega
      simp [weightNames, this, c]
  · obtain ⟨⟨L, i⟩, a, m⟩ := List.mem_flatMap.1 m; obtain ⟨⟨key, g⟩, b, rfl⟩ := List.mem_map.1 m
    obtain ⟨lt, e⟩ := Array.getElem?_eq_some_iff.1 (show M.settings.layers[i]? =
        some L by simpa [List.mem_zipIdx_iff_getElem?] using a)
    have h : M.settings.block (i + 1) = L := by simp [Ten.Settings.block, lt, e]
    obtain ⟨r, c, d⟩ := List.mem_map.1 (layer_ranges h (s L (e ▸ Array.getElem_mem lt)) (fun q m => ⟨(of_decide_eq_true
      (groups_pos (h ▸ M.settings.block_ok ok lt) q m)).2.1.ne'⟩) (List.mem_map_of_mem b))
    obtain ⟨rfl, u⟩ : r.key = key ∧ _ = g.map Readable.volume := Prod.mk.inj d
    exact .tail _ (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 lt,
        List.mem_map.2 ⟨r, c, by dsimp only at u ⊢; rw [u]; rfl⟩⟩))
omit [Stands Ten.hA heads 12] [Stands Ten.expert (share :: expert) 15] [Stands Ten.expert (owner :: expert) 15] in
theorem guard_both (s) : Bridge.tensors .guard (modelLaid ++ guardLaid) s = guardIn s := funext₃ fun i key l => by
  have : modelLaid.find? (·.n = ⟨.guard, i, key⟩) = none := List.find?_eq_none.2 fun x m e => by
    obtain ⟨q, k, rfl⟩ := laid_mem m; cases (names_kind _ (spot_named k)).1.symm.trans (congrArg (·.kind) (of_decide_eq_true e))
  simp only [guardIn, Bridge.tensors, Bridge.read, List.find?_append, this, Option.none_or]
end Readable.Direct
