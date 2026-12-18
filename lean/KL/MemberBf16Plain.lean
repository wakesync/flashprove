-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Plain.lean: plain conditions on numbers, under which some tensors in bf16's format have these numbers. -/
import KL.MemberBf16Kit
import KL.MixLine
import KL.PinRules
namespace KL.Bf16
open Finset Spec
namespace Whole
variable (X : Whole) (N : ℕ → Layer) (n k used : ℕ) (row : ℕ → ℕ)
/-- Words that follow from the frame and the rows of the menu. -/
abbrev given (key : String) : Prop := key ∈ ["far", "heat"] ∨ X.Z.fixes ≠ [] ∧ key ∈ ["turn_q", "turn_k"]
/-- n is the width and k the number of key heads, where the frame holds to these. -/
structure Lawful : Prop where
  finite : ∀ i key l, Finite (N i key l)
  norms : ∀ q ∈ X.Z.norms, Normed X.Z.width (N q.1 q.2)
  bits : ∀ i, ∀ key ∈ ["sources", "dense", "heard"], ∀ l, Bit (N i key l)
  sources : ∀ i < X.Z.layers, ∀ h < X.Z.heads, ∃ g < X.Z.sources, ∀ j, N i "sources" [h, j] = if j = g then 1 else 0
  tokens : 0 < used ∧ ∀ v, N 0 "head/unused" [v] = (if used ≤ v then 1 else 0) ∧ (used ≤ v → ∀ c, N 0 "head/lines" [v, c] = 0)
  turns : X.Z.fixes = [] → ∀ i, ∀ key ∈ ["turn_q", "turn_k"], ∀ l, |N i key l| ≤ 7
  rows : X.Z.fixes ≠ [] → ∀ i, row i < X.Z.rows.length
  heard : X.Z.bound → ∀ i < X.Z.layers, ∀ h < X.Z.heads, (∀ g, N i "heard" [h, g] = N i "sources" [h, g]) ∨ (∀ g, N i "heard" [h, g] = 0) ∧ ∀ d c, N i "o" [d, h, c] = 0
  groups : X.Z.groups → (0 < k ∧ k ≤ min X.Z.heads X.Z.sources) ∧ ∀ i < X.Z.layers, ∀ h < X.Z.heads,
    h < X.Z.heads / k * k ∧ N i "sources" [h, h % k] = 1 ∨ (∀ d c, N i "o" [d, h, c] = 0) ∧ ∀ g, N i "heard" [h, g] = 0
  routers : X.Z.routers → ∀ i < X.Z.layers, N i "dense" [0, 0] = 1 → ∀ l, N i "router" l = 0
  narrow : X.Z.narrow → (∀ q ∈ X.Z.norms, ∑ j ∈ range 4, N q.1 q.2 [0, j] = n ∧ ∑ j ∈ range 4, N q.1 q.2 [1, j] = ∑ j ∈ range 4, N 0 "last/numbers" [1, j]) ∧
    ∀ d, n ≤ d → (∀ v, N 0 "embedding/lines" [v, d] = 0) ∧ ∀ i, (∀ h c, N i "o" [d, h, c] = 0) ∧ ∀ j, N i "down" [d, j] = 0 ∧ ∀ e, N i "routed_down" [e, j, d] = 0
  pinned : (X.Z.least ≤ n ∧ (X.Z.epsilon ≠ 0 → ∑ j ∈ range 4, N 0 X.Z.firstNorm [1, j] = X.Z.epsilon / 2 ^ 64)) ∧ (X.Z.used ≠ 0 → min used X.ends.lines = min X.Z.used X.ends.lines) ∧
    (X.Z.keyHeads ≠ [] → k ∈ X.Z.keyHeads ∧ 0 < k ∧ k ≤ min X.Z.heads X.Z.sources) ∧
    ∀ i < X.Z.layers, (X.Z.pinAt i 0 < 2 → X.Z.hidden i = 0 → N i "dense" [0, 0] = X.Z.pinAt i 0) ∧ (X.Z.pinAt i 1 ≠ 0 → (X.Z.pinAt i 1).testBit (row i) ∧ row i < X.Z.rows.length)
/-- The tensors have these numbers within the sets' axes, and these rows. -/
structure Shows (sets : List Among) (w : Tensors) : Prop where
  same : ∀ q ∈ sets, ¬X.given q.key → ∀ l, List.Forall₂ (· ≤ ·) l (q.ixs.map Ix.top) → numbers w q.layer q.key l = N q.layer q.key l
  laid : ∀ i < X.Z.layers, X.fixed i → X.Z.Laid (numbers w i) (row i)
/-- What the check of a key's plainest weights gives. -/
structure Ready : Prop where
  ok : X.Z.ok X.B
  few : X.Z.sources < 2 ^ 100 ∧ 0 < X.Z.turns ∧ 0 < X.ends.lines
  pieced : X.pieced
  bound : X.Z.bound → X.Z.fixes ≠ []
  some : ∃ b, X.Format b
end Whole
/-- top has the picks by layer. A bit of 1 stands for attention, and for gated neurons. -/
structure Mix.Sizes.Lawful (S : Mix.Sizes) (Z : Frame) (N : ℕ → Layer) (n : ℕ) (top : ℕ → ℕ) : Prop where
  bits : (∀ l, Bit (N 0 "all/tenants" l)) ∧ ∀ i l, Bit (N i "awake" l)
  vacant : ∀ i < Z.layers, (∀ key ∈ if N 0 "all/tenants" [2 * i] = 1 then ["scan_z", "scan_x", "scan_bc", "scan_x_bias", "scan_bc_bias"] else ["q", "k", "v", "awake"], N i key = 0) ∧
    ∀ key ∈ if N 0 "all/tenants" [2 * i + 1] = 1 then ["shared_up", "picked_up"] else ["gate", "up", "routed_gate", "routed_up"], N i key = 0
  scan : ∀ i < Z.layers, let x := N i "scan_numbers"; let m := S.scan.frame.width
    (Normed m x ∧ ∑ j ∈ range 4, x [0, j] = m ∧ m ≤ 2 ^ 20 * ∑ j ∈ range 4, x [1, j]) ∧ (∀ l, |N i "scan_rate" l| ≤ 128 ∧ Grid 20 (N i "scan_rate" l)) ∧ ∀ g h, |∑ j ∈ range 4, N i "scan_rate" [g, h, j]| ≤ 128
  picks : ∀ i < Z.layers, (0 < top i ∧ top i ≤ S.chosen) ∧ (∀ key ∈ ["scale", "lift"], 0 ≤ N i key [0] ∧ N i key [0] < 2 ^ 56 ∧ Grid 64 (N i key [0])) ∧
    ∀ p, N i "live" [p] = (if p < top i then 1 else 0) ∧ N i "scale" [p] = (if p < top i then N i "scale" [0] else 0) ∧ N i "lift" [p] = N i "lift" [0]
  narrow : Z.narrow → ∀ i, ∀ key ∈ ["scan_out", "latent_out", "shared_down"], ∀ d l, n ≤ d → N i key (d :: l) = 0
  pinned : ∀ i < Z.layers, Z.pinAt i 2 ≤ top i ∧ (0 < Z.pinAt i 3 → top i ≤ Z.pinAt i 3)
namespace Whole.Shows
variable {X : Whole} {N row sets w w'} (h : X.Shows N row sets w)
include h
theorem mono {s} (sub : s ⊆ sets) : X.Shows N row s w := ⟨fun q m => h.same q (sub m), h.laid⟩
theorem layer (sub : X.sets ⊆ sets) {i s} (hi : i < X.Z.layers) (m : s ∈ words X.Z i) (free : ¬X.given s.1) {l} (le : List.Forall₂ (· ≤ ·) l (s.2.map Ix.top)) : numbers w i s.1 l = N i s.1 l := by
  simpa only [among_is] using h.same (X.among i s) (sub (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem m⟩))) (by simpa only [among_is]) l (by simpa only [among_is])
theorem last (sub : X.sets ⊆ sets) {s} (m : s ∈ lastShapes X.Z ++ X.endShapes) (free : ¬X.given s.1) {l} (le : List.Forall₂ (· ≤ ·) l (s.2.map Ix.top)) : numbers w 0 s.1 l = N 0 s.1 l := by
  simpa only [among_is] using h.same (X.among 0 s) (sub (List.mem_append_right _ (List.mem_map_of_mem m))) (by simpa only [among_is]) l (by simpa only [among_is])
/-- Other tensors that are equal on the sets' axes. -/
theorem congr (sub : X.sets ⊆ sets) (a : ∀ q ∈ sets, ∀ l, List.Forall₂ (· ≤ ·) l ((q.ixs ++ [Ix.num 3]).map Ix.top) → w' q.layer q.key l = w q.layer q.key l) : X.Shows N row sets w' := by
  have same (q) (m : q ∈ sets) (l) (le : List.Forall₂ (· ≤ ·) l (q.ixs.map Ix.top)) : numbers w' q.layer q.key l = numbers w q.layer q.key l := by
    rw [numbers, numbers, sum_congr rfl fun j k => by rw [a q m _ (List.map_append ▸ List.rel_append le (.cons (Nat.le_of_lt_succ (mem_range.1 k)) .nil))]]
  refine ⟨fun q m f l le => (same q m l le).trans (h.same q m f l le), fun i hi f t a p b k c j two => ?_⟩
  have s (u) (le : u ≤ 1) := same (X.among i _) (sub (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem (List.mem_append_left _ (turn_mem j))⟩))) [t, p, k, u]
    (by simp [among_is, Nemotron.each, Ix.top, tops, volume]; omega)
  simp only [among_is] at s; rw [s 0 zero_le_one, s 1 le_rfl]; exact h.laid i hi f t a p b k c j two
end Whole.Shows
end KL.Bf16
