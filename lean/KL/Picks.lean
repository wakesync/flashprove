-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Picks.lean: large maps among a branch's public data, which are checked as lists. -/
import KL.SpecBranch
namespace KL.Maps
open Spec
/-- A map from rows to columns, as a tensor of 0 and 1. -/
structure Pick where
  (name : Nm) (rows columns : ℕ) (target : ℕ → ℕ)
def Pick.datum (q : Pick) : Nm × List ℕ × (List ℕ → ℤ) := (q.name, [q.rows, q.columns], fun l => if l.getD 1 0 = q.target (l.headD 0) then 1 else 0)
/-- The branch without the large maps. -/
def lean (large : List String) (b : Branch) : Branch := { b with data := b.data.filter (·.1.key ∉ large) }
/-- The list has each large map of the data. -/
def Covers (large : List String) (l : List Pick) (D : Data) : Prop := ∀ q ∈ D, q.1.key ∈ large → ∃ x ∈ l, x.name = q.1 ∧ x.datum.2.1 = q.2.1 ∧ ∀ i, List.Forall₂ (· ≤ ·) i q.2.1 → x.datum.2.2 i = q.2.2 i
/-- The small data and the large maps are all data. -/
theorem Covers.based {large l E W} {b : Branch} (h : Covers large l b.data) (D : Spec.Based ((lean large b).data ++ (E ++ l.map (·.datum))) W) : Spec.Based (b.data ++ E) W := by
  refine ⟨D.small, List.forall_mem_append.2 ⟨fun q m => ?_, fun q m => D.data q (List.mem_append_right _ (List.mem_append_left _ m))⟩⟩
  by_cases c : q.1.key ∈ large; swap; · exact D.data q (List.mem_append_left _ (List.mem_filter.2 ⟨m, by simpa using c⟩))
  obtain ⟨x, k, a, s, e⟩ := h q m c
  exact fun i hi => a ▸ (D.data _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem k))) i (s ▸ hi)).trans (e i hi)
end KL.Maps
