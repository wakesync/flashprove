-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tables of a side that is off are quiet. -/
import Mixed.Homes
import Mixed.Quiet
import Direct.IndexBits
import Protocol.Mixed.Schedule
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy.Mixed
open KL KL.Spec KL.Bf16 List Bfloat Model
variable [M : Readable.Mixed] [B : Blends]
/-- The sites of a kind fill its tables. -/
theorem sides_filled {q} (m : q ∈ Readable.Mixed.sides) : ∃ i < M.frame.layers, ∃ k l key, (tenantSites i)[k]? = some l ∧
    q = (s!"{s!"layer{i}"}/{key}", 2 * i + k / 2, k % 2) ∧ ∃ n : ℕ, (∃ s ∈ l, s.table.table.key = key ∧ s.width = n) ∧
    ∀ j < n, ∃ s ∈ l, s.table.table.key = key ∧ s.first ≤ j ∧ j < s.first + s.entry.width := by
  obtain ⟨i, lt, m⟩ := mem_flatMap.1 m; obtain ⟨⟨keys, k⟩, u, m⟩ := mem_flatMap.1 m; obtain ⟨key, v, rfl⟩ := mem_map.1 m
  let data (s : Bf16.Site) := (s.table.table.key, s.width, s.first, s.entry.width)
  have all : ∀ p ∈ [["scores", "q", "kv", "o"], ["scan_z", "scan_bc", "scan_x", "scan_g"], ["neurons", "routed_neurons"], ["shared", "picked"]].zipIdx,
      ∀ key ∈ p.1, ∃ l ∈ ((tenantSites i).map (map data))[p.2]?, ∃ s ∈ l, s.1 = key ∧ ∀ j < s.2.1, ∃ s ∈ l, s.1 = key ∧ s.2.2.1 ≤ j ∧ j < s.2.2.1 + s.2.2.2 := by
    simp only [tenantSites, map, data, scores, queries, Bf16.keys, values, mixes, gateSite, neuronSite, site, Mix.Scan.gates, Mix.Scan.xGates, Mix.Scan.xs,
      Mix.Scan.bcGates, Mix.Scan.lows, Mix.Scan.outs, Mix.Experts.commons, Mix.Experts.squares, Bool.false_eq_true, if_true, if_false]
    decide +kernel
  obtain ⟨_, a, _, b, rfl, c⟩ := all _ u key v
  rw [getElem?_map] at a; obtain ⟨l, a', rfl⟩ := Option.mem_map.1 a; obtain ⟨s, b', rfl⟩ := mem_map.1 b
  exact ⟨i, mem_range.1 lt, k, l, _, a', rfl, _, ⟨s, b', rfl, rfl⟩, fun j lt => by
    obtain ⟨_, d, e⟩ := c j lt; obtain ⟨s, d', rfl⟩ := mem_map.1 d; exact ⟨s, d', e⟩⟩
variable [Setting] {all : List Site.V} {w : Tensors} {Θ : Tabs F}
theorem Homes.quiet (h : Homes all w Θ) (good : ∀ x ∈ all, x.Good) {q} (m : q ∈ Readable.Mixed.sides) {y : Ruled.V}
    (name : q.1 = y.toGrid.table.name) (own : Tenanted all y) (off : Off w q.2.1 q.2.2) : Quiet all y Θ := fun x p i => by
  obtain ⟨n, lt, k, l, key, u, rfl, _, ⟨s, a, b, rfl⟩, fill⟩ := sides_filled m
  have home s (a : s ∈ l) (b : s.table.table.key = key) : ∃ x ∈ all, x.id = y.id ∧
      (x.entry = s.entry ∧ x.first = s.first ∧ x.table.table.width = s.width) ∧ Rests x Θ :=
    let ⟨x, p, e, f, g⟩ := h n lt k l u s a; ⟨x, p, ((own x p).1).1 (e.trans (b ▸ name)), f, g off⟩
  have wide z (p : z ∈ all) i := (at_frame (θ := Θ) (η := 0) ((own z p).2 i).1).2.1
  obtain ⟨z, p', i', e, -⟩ := home s a b
  have pos := (all_fine _ (good x p).entry).2.2.2; have := (good x p).table.2.2; rw [wide x p i, ← wide z p' i', e.2.2] at this
  obtain ⟨s, a, b, c⟩ := fill x.first (by omega); obtain ⟨z, p', i', e, r⟩ := home s a b
  obtain rfl := ((own z p').2 i').2 x p i _ (e.1 ▸ e.2.1 ▸ c) ⟨le_rfl, by omega⟩
  exact ⟨r.1, fun η v => ⟨(r.2 η v).1, (r.2 η v).2.2⟩⟩
end Readable.Direct.Dy.Mixed
