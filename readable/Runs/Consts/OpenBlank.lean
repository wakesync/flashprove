-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Reach
/- A layout that holds all small tensors holds the plainest ones, and any entries in one tensor. -/
open KL KL.Even KL.Bridge KL.Spec KL.Ends
namespace Consts
/-- Each value reads its own indices alone, on the axes of its tensor. -/
def Axes.plain (A : Axes) (q : Nm × List Var × Ex) : Bool := q.1.kind == .weight && q.2.2.names.isEmpty && q.2.2.free.all (q.2.1.contains ·) && (A.lookup q.1.layer).any (·.lookup q.1.key == some (tops q.2.1))
theorem found {α} {l : List α} {f : α → Nm} (h : (l.map f).Nodup) {y} (m : y ∈ l) : l.find? (f · = f y) = some y := by
  obtain ⟨y', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x => f x = f y).2 ⟨y, m, by simp⟩)
  rwa [List.inj_on_of_nodup_map h (List.mem_of_find?_eq_some e) m (by simpa using List.find?_some e)] at e
section
variable {p : ℕ} [Big p] {A : Axes} {shape laid word d zeros first}
theorem lying {b : Blank} (pr : (p : ℤ) = prime) (o : Onto p shape laid word d zeros) (bare : neat first = []) (lie : A.Lie laid) (once : (laid.map (·.n)).Nodup) (apart : (b.map (·.1)).Nodup) (c : b.all A.plain = true) :
    Lying p shape laid word d zeros b first := by
  let T : Tensors := fun i k l => ((b.find? (·.1 = ⟨.weight, i, k⟩)).elim 0 fun q => (q.2.2.val 0 (envAt q.2.1 l) : ZMod p)).valMinAbs
  obtain ⟨w, a, same, z⟩ := o T fun _ _ _ => least_small pr _
  refine ⟨w, ⟨a, bare ▸ nofun⟩, ⟨fun n => tensors n.kind laid w n.layer n.key, ⟨fun _ _ => least_small pr _, fun q m => ?_⟩, rfl, rfl⟩, z⟩
  replace c := List.all_eq_true.1 c q m
  simp only [Axes.plain, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, List.isEmpty_iff, List.all_eq_true, List.contains_iff_mem] at c
  obtain ⟨⟨⟨k, none⟩, free⟩, own, u, v⟩ := c; obtain ⟨x, mx, n, t⟩ := lie _ (looked u) _ (looked v); dsimp only at n t
  have is : q.1 = ⟨.weight, q.1.layer, q.1.key⟩ := by rw [← k]
  refine ⟨fun e he => ?_, fun l hl => ?_⟩
  · have := same x mx (q.2.1.map e) (t ▸ by rw [tops, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact List.forall₂_same.2 fun v _ => he v)
    rw [n] at this; dsimp only at this ⊢; rw [k, this, ← pr, ← ZMod.intCast_zmod_eq_zero_iff_dvd, q.2.2.val_congr (W := 0) e (by simp [none]), q.2.2.val_free (e' := envAt q.2.1 (q.2.1.map e)) fun v m => (envAt_map e (free v m)).symm]
    simp only [T, ← is, found apart m]; simp
  · simp only [tensors, Bridge.read, k, ← n, found once (List.mem_filter.1 mx).1, Option.elim, if_neg (mt axes_iff.2 (t ▸ hl))]; simp
end
theorem single {p shape laid word d zeros x n} (o : Onto p shape laid word d zeros) (f : laid.find? (·.n = n) = some x) : Onto p shape [x] [] 0 [] := fun T small => by
  obtain ⟨w, a, same, -⟩ := o T small; obtain rfl : x.n = n := by simpa using List.find?_some f
  refine ⟨w, a, fun y m l hl => ?_, fun _ _ => by simp⟩
  obtain ⟨m, k⟩ := List.mem_filter.1 m; cases List.mem_singleton.1 m
  rw [← same x (List.mem_filter.2 ⟨List.mem_of_find?_eq_some f, k⟩) l hl]; simp only [tensors, Bridge.read, ← (of_decide_eq_true k).1, f, List.find?, decide_true]
end Consts
