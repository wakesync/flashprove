-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The committed tensors' names in the rules (KL.Ten, KL.Ends), with the axes of each index. -/
import Direct.Shape
namespace Readable.Direct
open KL KL.Spec Model
variable [M : Model]

def featureGroups (K : Ten.Coding) : List Axes := [(features K).take 1, (features K).drop 1]
def keyCuts : List Axes := [heads, [pair], coordinate]
def neuronGroups (L : Layer) (H : Ten.Half) : List Axes := [(neurons L H).take 2, (neurons L H).drop 2]
def halfGroups (L : Layer) (name : String) (H : Ten.Half) (under : List Axes) : List (String × List Axes) :=
  [(name ++ "gate", under ++ (neuronGroups L H ++ featureGroups L.code)),
      (name ++ "up", under ++ (neuronGroups L H ++ featureGroups L.code)),
    (name ++ "down", under ++ channels :: neuronGroups L H)]
def layerGroups (L : Layer) : List (String × List Axes) := let wide := featureGroups M.settings.code
  [("q", [Model.query] :: (keyCuts ++ wide)), ("k", keyCuts ++ wide), ("v", keyCuts ++ wide), ("first_k", keyCuts),
    ("first_v", keyCuts), ("o", channels :: [Model.query] :: keyCuts)] ++ halfGroups L "" L.plain [] ++
    L.router.toList.flatMap fun R => ("router", [share :: expert, channels]) :: halfGroups L "routed_" R.half [owner :: expert]
def endBooking : List (String × Nm × List Axes) :=
  [("embedding/lines", ⟨.weight, 0, "embedding/lines"⟩, [ownedLines, channels]),
    ("head/lines", ⟨.weight, 0, "head/lines"⟩, [headLines, features M.settings.code]),
    ("safeguard/words", ⟨.guard, 0, "safeguard/words"⟩, [guardLines, probe :: channels]),
    ("safeguard/steps", ⟨.guard, 0, "safeguard/steps"⟩, [ownedLines, [pattern], [state]])]
/-- Layer i of the text is layer i + 1 of the rules. -/
def booking : List (String × Nm × List Axes) := endBooking ++ M.settings.layers.toList.zipIdx.flatMap fun (L, i) =>
  (layerGroups L).map fun (key, g) => (s!"layer{i}" ++ "/" ++ key, ⟨.weight, i + 1, key⟩, g)
abbrev allOracles : List (List Shape) := modelOracles.map (·.2) ++ [guardOracle]
def declared : List Shape := allOracles.flatten
theorem layerGroups_flatten (L : Layer) : (layerGroups L).map (fun q => (q.1, q.2.flatten)) = (layerTensors L).map fun q =>
    (q.1, q.2.1) := by
  have k (n) (l m : Axes) : l.take n ++ (l.drop n ++ m) = l ++ m := by rw [← List.append_assoc, List.take_append_drop]
  cases h : L.router <;> simp [layerGroups, layerTensors, halfGroups, neuronGroups, featureGroups, keyCuts, queryAxes, keyAxes,
      h, k, -List.drop_one]
theorem booked_layer {L i key g} (h : M.settings.layers[i]? = some L) (m : (key, g) ∈ layerGroups L) :
    (s!"layer{i}" ++ "/" ++ key, ⟨.weight, i + 1, key⟩, g) ∈ booking :=
  List.mem_append_right _ (List.mem_flatMap.2
    ⟨(L, i), by simpa [List.mem_zipIdx_iff_getElem?] using h, List.mem_map.2 ⟨_, m, rfl⟩⟩)
/-- Each booked name is declared, on the axes of its groups. -/
theorem booked_declared {q} (m : q ∈ booking) : ∃ x ∈ declared, x.name = q.1 ∧ x.rows ++ x.columns = q.2.2.flatten := by
  rcases List.mem_append.1 m with m | m
  · simp only [endBooking, List.mem_cons, List.not_mem_nil, or_false] at m
    simp only [declared, allOracles, modelOracles, guardOracle, List.map_cons, List.cons_append, List.flatten_cons,
        List.flatten_append, List.nil_append]
    rcases m with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self, rfl, by simp [← List.append_assoc]⟩
    · exact ⟨_, .tail _ List.mem_cons_self, rfl, by simp [headLines]⟩
    · exact ⟨_, .tail _ (.tail _ (List.mem_append_right _ List.mem_cons_self)), rfl, by simp⟩
    · exact ⟨_, .tail _ (.tail _ (List.mem_append_right _ (.tail _ List.mem_cons_self))), rfl, by simp [← List.append_assoc]⟩
  · obtain ⟨⟨L, i⟩, a, m⟩ := List.mem_flatMap.1 m; obtain ⟨⟨key, g⟩, b, rfl⟩ := List.mem_map.1 m
    obtain ⟨⟨k, axes, bits⟩, c, d⟩ := List.mem_map.1 (layerGroups_flatten L ▸
        List.mem_map_of_mem (f := fun q : String × List Axes => (q.1, q.2.flatten)) b)
    obtain ⟨rfl, rfl⟩ : k = key ∧ axes = g.flatten := Prod.mk.inj d
    refine ⟨shaped s!"layer{i}/{k}" _ bits, ?_, rfl, List.take_append_drop ..⟩
    simp only [declared, allOracles, modelOracles, List.map_cons, List.cons_append, List.flatten_cons, List.flatten_append,
        List.map_map, List.nil_append]
    refine .tail _ (.tail _ (List.mem_append_left _ (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨oracleOf i k, ?_, rfl⟩, ?_⟩)))
    · exact List.mem_eraseDups.2 (List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨_, a, List.mem_map.2 ⟨_, c, rfl⟩⟩, rfl⟩)
    · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, a, List.mem_map.2 ⟨_, c, rfl⟩⟩, by simp⟩, rfl⟩
theorem booked_axes (n : (declared.map (·.name)).Nodup) {x q} (d : x ∈ declared) (m : q ∈ booking) (e : x.name = q.1) :
    x.rows ++ x.columns = q.2.2.flatten := by
  obtain ⟨y, a, b, c⟩ := booked_declared m; rwa [List.inj_on_of_nodup_map n d a (e.trans b.symm)]
omit M in
theorem neurons_eq (L : Layer) (H : Ten.Half) : ∃ a b c d : Axis, neurons L H = [a, b, c, d] ∧ a.size * b.size = H.groups.size ∧
    c.size = 4 ∧ d.size = 32 := by
  have x : largestDivisor (128 * H.groups.size) 32 = 32 := largestDivisor_eq ⟨4 * H.groups.size, by ring⟩
  have y : 128 * H.groups.size / 32 = 4 * H.groups.size := by omega
  have z : largestDivisor (4 * H.groups.size) 4 = 4 := largestDivisor_eq (dvd_mul_right ..)
  refine ⟨_, _, _, _, rfl, ?_⟩
  simp [axis, x, y, z, Nat.div_mul_cancel (largestDivisor_dvd (n := H.groups.size) four_pos)]
instance {L H} : Stands Llama.member ((neurons L H).drop 2) 17 := ⟨rfl,
    by obtain ⟨a, b, c, d, e, -, x, y⟩ := neurons_eq L H; simp [e, x, y]⟩
omit M in
theorem volume_groups {L H} : Readable.volume ((neurons L H).take 2) = H.groups.size := by
  obtain ⟨a, b, c, d, e, x, -⟩ := neurons_eq L H; simp [e, x]
instance {L} {H : Ten.Half} [h : NeZero H.groups.size] : Stands H.axis ((neurons L H).take 2) 16 :=
  ⟨rfl, by have := h.pos; rw [volume_groups, Ten.Half.axis_top]; omega⟩
omit M in
theorem groups_pos {S : Ten.Settings} {L : Layer} (ok : L.ok S) : ∀ q ∈ Model.halves L, q.2.ok (S.bound q.2) := by
  have := (of_decide_eq_true ok).2.2.1
  simpa [Model.halves, Ten.Block.halves] using this
instance {L H} : Names (neurons L H) (["neurons0", "neurons1"] ++ ["neurons2", "neurons3"]) := by
  rw [← List.take_append_drop 2 (neurons L H)]; infer_instance
theorem bare_declared (h : Bare heads) : ∀ x ∈ declared, Bare (x.rows ++ x.columns) := by
  have a {A B} : Bare (A ++ B) ↔ Bare A ∧ Bare B := List.forall_mem_append
  have c {x s A} [n : Name x s] : Bare (x :: A) ↔ Bare A := List.forall_mem_cons.trans (and_iff_right n.bare)
  have n (A) {l} [k : Names A l] := k.bare
  have f (K) : Bare (features K) := List.take_append_drop 1 (features K) ▸ n _
  have o : Bare ownedLines := c.2 fun x m => n embeddingLines x (List.mem_of_mem_tail m)
  simp only [declared, allOracles, modelOracles, guardOracle, List.map_cons, List.cons_append, List.flatten_cons,
      List.flatten_append, List.nil_append,
    List.forall_mem_cons, List.forall_mem_append, List.flatten_nil, ← List.append_assoc, List.take_append_drop]
  refine ⟨a.2 ⟨o, n _⟩, a.2 ⟨fun x m => n headLines x (List.mem_of_mem_dropLast m), c.2 (f _)⟩, fun x m => ?_, n _, a.2 ⟨o, n _⟩,
      nofun⟩
  simp only [List.mem_flatten, List.mem_map] at m
  obtain ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, m⟩ := m
  simp only [List.mem_map, List.mem_filter, List.mem_flatMap] at m
  obtain ⟨_, ⟨⟨⟨L, i⟩, -, q, m, rfl⟩, -⟩, rfl⟩ := m
  simp only [shaped, List.take_append_drop]; revert q
  cases r : L.router <;> simp only [layerTensors, r, Option.toList, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.forall_mem_cons,
    queryAxes, keyAxes, a, c (x := pair), c (x := Model.query), c (x := share), c (x := owner), h, f, n coordinate, n channels,
        n expert, n (neurons L _),
    and_self, List.not_mem_nil, false_imp_iff, implies_true]
end Readable.Direct
