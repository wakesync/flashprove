-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WidthRules.lean: the one-time rules that give all norms one whole width and one epsilon, and keep the stream at 0 from that width on. -/
import KL.TurnRules
namespace KL.Bf16.Frame
open Spec Nemotron
open Whole (counted)
variable (Z : Frame)
/-- The bit of a channel that the model uses. -/
def live : Ex := .leaf ⟨.cell, 0, "width/live"⟩ [.num 0, .on [Z.d]]
def norms : List (ℕ × String) := ((List.range Z.layers).flatMap fun i => [(i, "numbers1"), (i, "numbers2")]) ++ [(0, "last/numbers")]
def firstNorm : String := if Z.layers = 0 then "last/numbers" else "numbers1"
/-- The matrices that add to the stream. -/
def adding (i : ℕ) : List (String × List Ix) := ("o", .on [Z.d] :: channel Z.head) :: if Z.hidden i = 0 then [("down", each [Z.d, Z.neuron]), ("routed_down", each [Z.expert, Z.neuron, Z.d])] else [("down", each [Z.d, Z.wide i])]
def normTotals (q : ℕ × String) : Ex := .sum piece (counted q.1 q.2 (each [number, piece]) 64)
def widthData : Data := if Z.narrow then [(⟨.data, 0, "width/odd"⟩, [Z.width - 1], fun l => 2 * l.headD 0 + 1)] else []
/-- **The rules.** The live channels are the first n, since no other n odd numbers add up to only n ^ 2. -/
def widthRules (word : Var) : Rules := if Z.narrow then
  { zero := [.sum Z.d (datum "width/odd" [Z.d] * Z.live) - .sum Z.d Z.live * .sum Z.d Z.live, .sum piece (counted 0 Z.firstNorm [.num 0, .on [piece]] 64) - .num (2 ^ 64) * .sum Z.d Z.live] ++
      Z.norms.tail.map (normTotals · - normTotals (0, Z.firstNorm)) ++ (List.range Z.layers).flatMap (fun i => (Z.adding i).map fun q => (1 - Z.live) * counted i q.1 q.2 133) ++
      [(1 - Z.live) * counted 0 "embedding/lines" (each [word, Z.d]) 133]
    within := [(⟨.cell, 0, "width/live"⟩, each [Axis.limb 1, Z.d], 0, 1)] } else {}
variable {Z}
theorem norms_eq : Z.norms = (0, Z.firstNorm) :: Z.norms.tail := by unfold norms firstNorm; cases Z.layers <;> simp [List.range_succ_eq_map]
theorem first_mem : (0, Z.firstNorm) ∈ Z.norms := by rw [norms_eq]; exact .head _
theorem mem_norms {i key} : (i, key) ∈ Z.norms ↔ i < Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ i = 0 ∧ key = "last/numbers" := by
  simp only [norms, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  exact or_congr_left ⟨by rintro ⟨_, a, ⟨rfl, b⟩ | ⟨rfl, b⟩⟩ <;> simp [a, b], fun h => ⟨i, h.1, h.2.imp (⟨rfl, ·⟩) (⟨rfl, ·⟩)⟩⟩
theorem width_reads {keys D} (word) (k : "width/live" ∈ keys) (s : Z.widthData ⊆ D) : (Z.widthRules word).reads keys D := by
  have up (n f) : (Ex.upTo n f).reads keys D = (List.range n).all fun k => (f k).reads keys D := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.reads]
  have add (a b : Ex) : (a * b).reads keys D = (a.reads keys D && b.reads keys D) ∧ (a - b).reads keys D = (a.reads keys D && b.reads keys D) ∧ (1 : Ex).reads keys D := ⟨rfl, rfl, rfl⟩
  have c (i key ixs u) : (counted i key ixs u).reads keys D := by simp [counted, up, add, Ex.reads, Spec.seen]
  have h (ixs) : seen keys D ⟨.cell, 0, "width/live"⟩ ixs := by simp [Spec.seen, k]
  unfold widthRules; split; swap; · rfl
  rename_i a
  have d : seen keys D ⟨.data, 0, "width/odd"⟩ (each [Z.d]) := decide_eq_true (.inr (.inr ⟨_, s (by rw [widthData, if_pos a]; exact .head _), rfl, by simp [each, Ix.top]⟩))
  simp [Rules.reads, add, Ex.reads, c, h, d, live, normTotals, datum, or_imp, forall_and, -List.map_tail]
end KL.Bf16.Frame
