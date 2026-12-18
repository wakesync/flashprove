-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BudgetFacts.lean: what the budgets read. -/
import Mathlib
import KL.BudgetCosts
namespace KL.Budget
open Kind Size
/-- The sizes that the costs of a kind read. -/
def Kind.reads : Kind → List Size
  | stream => [width] | layer => [width, keys, queries, parts, groups] | routed => [width, neurons, experts] | causal => heads | tiled => [width, keys, parts, groups] | ranked => [width, neurons, experts, chosen]
  | queryNorm | keyNorm => [keys] | outNorm => [width, keys] | downNorm => [width, parts] | mamba => [width, scans, pairs] | narrow | wide => [width, pairs] | attention => [width, keys, queries]
  | latent => [width, neurons, chosen, shared] | fine | coarse => [neurons, experts, bytes]
def Cost.ok (x : Cost) : Bool := x.sizes.all fun q => q.1 ∈ x.kind.reads ∧ 0 < q.2
variable {depth : ℕ}
theorem lines_ok {b} : ∀ l ∈ lines depth b, ∀ q ∈ l.costs, q.2.ok := by
  have a (n c i) : ∀ q ∈ activations n c i, ∀ x ∈ q.2, x.ok := by simp only [activations, List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> (try split) <;> simp [Cost.ok, whole, Kind.reads, or_imp, forall_and]
  have d (n c due) : ∀ q ∈ dueAt depth n c due, q.2.ok := by simp only [dueAt, List.forall_mem_flatMap, List.forall_mem_map, List.mem_filter]; exact fun i _ q m => a n c i q m.1
  have c : ∀ x ∈ checkpoints, x.ok := by decide
  have r (n) : ∀ x ∈ rowStats n, x.ok := by simp only [rowStats]; split <;> simp [Cost.ok, whole, Kind.reads, or_imp, forall_and]
  have t : ∀ l ∈ weights, ∀ q ∈ l, q.2.ok := by decide
  unfold lines; split <;> simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.mem_filter, List.forall_mem_cons]
  exacts [⟨⟨⟨fun _ _ => d _ _ _, fun _ _ => c⟩, fun _ _ => r _⟩, fun _ _ => d _ _ _⟩, fun l m _ _ i h q k => t _ (List.of_mem_zip m).1 q k.1, fun _ _ _ _ => ⟨by decide, by decide, nofun⟩, ⟨fun _ _ => rfl, nofun⟩]
theorem Cost.mono {x : Cost} {M N : Counts} {i} (h : M.has i x.kind → N.has i x.kind ∧ ∀ q ∈ x.sizes, M.size i x.kind q.1 ≤ N.size i x.kind q.1) : x.at M i ≤ x.at N i := by
  unfold Cost.at; split; swap; · exact Nat.zero_le _
  obtain ⟨a, b⟩ := h ‹_›
  rw [if_pos a]; exact Nat.mul_le_mul_left _ (List.prod_le_prod' fun q m => Nat.div_le_div_right (by have := b q m; omega))
/-- **Smaller sizes keep the budgets too**; only what is there, in the class's layers, is read. -/
theorem Keeps.mono {bounds} {M N : Counts} (k : Keeps depth bounds N) (h : ∀ i < depth, ∀ kind, M.has i kind → N.has i kind ∧ ∀ s ∈ kind.reads, M.size i kind s ≤ N.size i kind s) : Keeps depth bounds M := fun l m => by
  obtain ⟨b, -, x⟩ := List.mem_flatMap.1 m
  exact (List.sum_le_sum fun q y => Cost.mono fun z => (h _ (lines_near l x q y) _ z).imp_right fun a s u => a _ (of_decide_eq_true (List.all_eq_true.1 (lines_ok l x q y) s u)).1).trans (k l m)
end KL.Budget
