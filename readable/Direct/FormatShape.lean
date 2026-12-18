-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The committed tensors of the text are those of the format. -/
import Direct.FormatFlat
import Direct.Shape
namespace Readable.Direct.Once
open Model
open KL.Ten hiding features neurons expert
variable [M : Model] {i : ℕ}
theorem volume_columns (K : Coding) : volume ((features K).drop 1) = K.columns := (Stands.size (v := K.column)).trans K.axes.2.1
theorem volume_features (K : Coding) : volume (features K) = K.features * K.columns := by
  rw [← List.take_append_drop 1 (features K), volume_append, volume_columns, Stands.size (v := K.axis), K.axes.1]
theorem volume_coordinate : volume coordinate = 64 := volume_splitAxis (by simp)
theorem pieces_eq (cut : evenlyCut) (h : volume heads = dims.heads) (L : Block) :
    (layerTensors L).map (fun x => (x.1, volume x.2.1, x.2.2)) = pieces M.settings L := by
  obtain ⟨c, -, -, e⟩ := of_decide_eq_true cut
  have n (H) : volume (neurons L H) = H.groups.size * 128 := (volume_splitAxis (by simp)).trans (mul_comm ..)
  have e (x) : M.cards * (volume Model.expert * x) = dims.experts * x := by rw [← mul_assoc, Model.expert, volume_splitAxis (by simp), Nat.mul_div_cancel' e]
  unfold layerTensors pieces
  cases L.router <;> simp [queryAxes, keyAxes, Model.query, pair, share, owner, cardAxis, axis, Outline.cards, volume_features, volume_coordinate, n, e, c, h, mul_assoc,
    show ∀ x, 2 * (64 * x) = 128 * x by omega]
theorem cap_axes : ∀ x ∈ layerTensors (M.settings.block i), ∀ q ∈ (caps M.settings i).find? (·.key = x.1), ∃ lines,
    x.2.1 = lines ++ Model.features (codeOf q.gauge) ∧ (x.1 = "q" → lines = queryAxes) ∧ (x.1 = "k" → lines = keyAxes) := by
  unfold layerTensors caps; generalize M.settings.block i = L
  cases R : L.router <;> simp only [Block.halves, R, Half.caps, Option.toList, List.map, List.flatMap_cons, List.flatMap_nil] <;> split_ifs <;>
    simp [codeOf_gauge, ← List.append_assoc, ← List.cons_append, -List.append_assoc, -List.cons_append] <;> exact ⟨_ :: _, rfl⟩
theorem caps_found {P : KL.Ints.Cap → Prop} (h : ∀ x ∈ layerTensors (M.settings.block i), ∀ q ∈ (caps M.settings i).find? (·.key = x.1), P q) :
    ∀ q ∈ caps M.settings i, P q := by
  revert h; unfold layerTensors caps; generalize M.settings.block i = L
  cases R : L.router <;> simp only [Block.halves, R, Half.caps, Option.toList, List.map, List.flatMap_cons, List.flatMap_nil] <;> split_ifs <;> simp <;> simp +contextual only [and_self, implies_true]
/-- The names and axes of all tensors of the model commitment. -/
def booked : List (String × Axes) := (modelOracles.flatMap (·.2)).map fun x => (x.name, x.rows ++ x.columns)
theorem booked_layer {L j x} (m : (L, j) ∈ M.settings.layers.toList.zipIdx) (k : x ∈ layerTensors L) : (s!"layer{j}/{x.1}", x.2.1) ∈ booked := by
  refine List.mem_map.2 ⟨shaped s!"layer{j}/{x.1}" x.2.1 x.2.2, ?_, Prod.ext rfl (List.take_append_drop ..)⟩
  have a := List.mem_flatMap_of_mem (f := fun y => (layerTensors y.1).map fun x => (oracleOf y.2 x.1, shaped s!"layer{y.2}/{x.1}" x.2.1 x.2.2)) m (List.mem_map_of_mem k)
  exact List.mem_flatMap.2 ⟨_, .tail _ (.tail _ (List.mem_map_of_mem (List.mem_eraseDups.2 (List.mem_map_of_mem a)))),
    List.mem_map_of_mem (List.mem_filter.2 ⟨a, by simp⟩)⟩
theorem booked_embedding : ("embedding/lines", ownedLines ++ Outline.channels) ∈ booked := List.mem_map.2 ⟨_, .head _, by simp [← List.append_assoc]⟩
theorem booked_head : ("head/lines", headLines ++ Model.features M.settings.code) ∈ booked := List.mem_map.2 ⟨_, .tail _ (.head _), rfl⟩
end Readable.Direct.Once
