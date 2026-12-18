-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberLaid.lean: tensors that are 0 outside listed shapes are, on a layout with room for these, read back whole. -/
import KL.BridgeEstates
import KL.MenuSame
namespace KL.Bridge
open Spec
/-- Layer, key and the last index on each axis. -/
abbrev Shapes := List (ℕ × String × List ℕ)
def Shapes.Hold (s : Shapes) (w : Tensors) : Prop := ∀ i k l, w i k l ≠ 0 → ∃ t, (i, k, t) ∈ s ∧ List.Forall₂ (· ≤ ·) l t
def Shapes.Lie (s : Shapes) (laid : List Entry) : Prop := ∀ q ∈ s, ∃ x ∈ freed laid, x.n = ⟨.weight, q.1, q.2.1⟩ ∧ List.Forall₂ (· ≤ ·) q.2.2 (tops x.axes)
/-- **The test.** -/
def Shapes.lie (s : Shapes) (laid : List Entry) : Bool := let all := (freed laid).toArray; let at' := Std.HashMap.ofList ((freed laid).map (·.n)).zipIdx
  s.all fun q => let n : Nm := ⟨.weight, q.1, q.2.1⟩; all[at'.getD n 0]?.any fun x => x.n = n ∧ List.Forall₂ (· ≤ ·) q.2.2 (tops x.axes)
theorem Shapes.lie_ok {s : Shapes} {laid} (h : s.lie laid) : s.Lie laid := fun q m => by
  obtain ⟨x, a, b⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.1 h q m)
  exact ⟨x, by simpa using List.mem_of_getElem? (by simpa using a), of_decide_eq_true b⟩
/-- What ranges and sets name. -/
def Shapes.of (R : Rules) (sets : List Among) : Shapes := (R.within.filter (·.1.kind = .weight)).map (fun q => (q.1.layer, q.1.key, q.2.1.map Ix.top)) ++ sets.map fun q => (q.layer, q.key, (q.ixs ++ [Ix.num 3]).map Ix.top)
theorem Shapes.of_lie {laid R sets} (h : withinAxes laid R sets) : (Shapes.of R sets).Lie laid := by
  obtain ⟨-, -, a, b⟩ := of_decide_eq_true h
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q m => ?_, List.forall_mem_map.2 fun q m => (of_decide_eq_true (List.all_eq_true.1 b q m)).resolve_left (· rfl)⟩
  obtain ⟨m, k⟩ := List.mem_filter.1 m; replace k := of_decide_eq_true k
  obtain ⟨x, u, v, y⟩ := (of_decide_eq_true (List.all_eq_true.1 a q m)).resolve_left (· k)
  exact ⟨x, u, by rw [v, ← k], y⟩
def Shapes.Same (s : Shapes) (w' w : Tensors) : Prop := ∀ q ∈ s, ∀ l, List.Forall₂ (· ≤ ·) l q.2.2 → w' q.1 q.2.1 l = w q.1 q.2.1 l
theorem Shapes.same {s : Shapes} {laid w' w} (lie : s.Lie laid) (agree : Agree laid w' w) : s.Same w' w := fun q m l le => by
  obtain ⟨e, a, n, b⟩ := lie q m
  simpa only [n] using agree e a l (List.forall₂_iff_get.2 ⟨le.length_eq.trans b.length_eq, fun j u v => (le.get u (le.length_eq ▸ u)).trans (b.get _ v)⟩)
theorem Shapes.twins {p} [Big p] {s : Shapes} {laid w} {x : List ℕ → ZMod p} (hold : s.Hold w) (same : s.Same (tensors .weight laid x) w) (agree : Agree (proper laid) (tensors .weight laid x) w) : Twins (tensors .weight laid x) w := fun i k free => funext fun l => by
  have at' (e) (m : e ∈ freed (proper laid)) (n : e.n = ⟨.weight, i, k⟩) (a) := n ▸ agree e m l a
  by_cases z : w i k l = 0; swap
  · obtain ⟨t, m, le⟩ := hold i k l z; exact same _ m l le
  cases e : laid.find? (·.n = ⟨.weight, i, k⟩); · simp [tensors, read, e, z]
  rename_i y; have n : y.n = ⟨.weight, i, k⟩ := by simpa using List.find?_some e
  by_contra c; refine c ?_
  rw [z, tensors, read, e, Option.elim_some, if_neg fun a => c (at' _ (by simp [freed, proper, List.mem_of_find?_eq_some e, n, free.1, free.2]) n (axes_iff.2 a))]; simp
theorem Agree.proper {laid a b} (h : Agree laid a b) : Agree (proper laid) a b := fun x m => h x (by simp only [freed, Bridge.proper, List.mem_filter] at m ⊢; exact ⟨m.1.1, m.2⟩)
end KL.Bridge
