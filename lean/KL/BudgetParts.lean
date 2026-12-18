-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BudgetParts.lean: the fewest parts cost least, but at six sizes. -/
import KL.BudgetFacts
import KL.DslRequire
import KL.CcView
namespace KL.Budget
open Kind Size
/-- A cost reads the parts only beside the groups: all of them, none, or in 32s. -/
def Cost.parted (x : Cost) : Bool := let l := x.sizes.filter (·.1 ∈ [Size.parts, .groups]); l ∈ [[], [(Size.parts, 1)], [(Size.parts, 1), (groups, 1)], [(Size.parts, 1), (groups, 32)]]
/-- Three parts cost less than two here. -/
def uneven (n : ℕ) : Bool := 64 < n ∧ n ≤ 96 ∧ 6 ∣ n
variable {depth : ℕ}
theorem lines_parted {b} : ∀ l ∈ lines depth b, ∀ q ∈ l.costs, q.2.parted := by
  have a (n c i) : ∀ q ∈ activations n c i, ∀ x ∈ q.2, x.parted := by simp only [activations, List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> (try split) <;> simp [Cost.parted, whole, or_imp, forall_and]
  have d (n c due) : ∀ q ∈ dueAt depth n c due, q.2.parted := by simp only [dueAt, List.forall_mem_flatMap, List.forall_mem_map, List.mem_filter]; exact fun i _ q m => a n c i q m.1
  have c : ∀ x ∈ checkpoints, x.parted := by decide
  have r (n) : ∀ x ∈ rowStats n, x.parted := by simp only [rowStats]; split <;> simp [Cost.parted, whole, or_imp, forall_and]
  have t : ∀ l ∈ weights, ∀ q ∈ l, q.2.parted := by decide
  unfold lines; split <;> simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.mem_filter, List.forall_mem_cons]
  exacts [⟨⟨⟨fun _ _ => d _ _ _, fun _ _ => c⟩, fun _ _ => r _⟩, fun _ _ => d _ _ _⟩, fun l m _ _ i h q k => t _ (List.of_mem_zip m).1 q k.1, fun _ _ _ _ => ⟨by decide, by decide, nofun⟩, ⟨fun _ _ => rfl, nofun⟩]
theorem Keeps.reparted {bounds} {M N : Counts} (k : Keeps depth bounds N) (has : M.has = N.has) (h : ∀ i < depth, ∀ kind, let m := M.size i kind; let n := N.size i kind
    (∀ s ∉ [Size.parts, .groups], m s = n s) ∧ m .parts ≤ n .parts ∧ m .parts * m groups ≤ n .parts * n groups ∧ m .parts * up (m groups) 32 ≤ n .parts * up (n groups) 32) : Keeps depth bounds M := fun l m => by
  obtain ⟨b, -, x⟩ := List.mem_flatMap.1 m; refine (List.sum_le_sum fun q y => ?_).trans (k l m)
  obtain ⟨a, h⟩ := h _ (lines_near l x q y) q.2.kind; have p := of_decide_eq_true (lines_parted l x q y)
  unfold Cost.at; rw [has]; split; swap; · rfl
  have e (f : Size × ℕ → ℕ) := ((List.filter_append_perm (·.1 ∈ [Size.parts, .groups]) q.2.sizes).map f).prod_eq
  rw [← e, ← e, List.map_append, List.map_append, List.prod_append, List.prod_append]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ (congrArg _ (List.map_congr_left fun s u => by rw [a _ (by simpa using (List.mem_filter.1 u).2)])).le)
  generalize List.filter _ _ = z at p ⊢; simp only [List.mem_cons, List.not_mem_nil, or_false] at p; rcases p with rfl | rfl | rfl | rfl <;> simp [h, show ∀ x, up x 1 = x from fun x => by simp [up]]
end KL.Budget
namespace KL.Dsl
open Cost Budget Menu.Views
theorem partsOf_least : ∀ n ≤ 256, ∀ p ∈ [1, 2, 3, 4], n % p = 0 ∧ n / p ≤ 64 → let q := partsOf n
    (q ∈ [1, 2, 3, 4] ∧ n % q = 0 ∧ n / q ≤ 64) ∧ q ≤ p ∧ q * (n / q) ≤ p * (n / p) ∧ (¬uneven n → q * Budget.up (n / q) 32 ≤ p * Budget.up (n / p) 32) := by decide +kernel
/-- **The budgets hold at the fewest parts**, but in layers of the six sizes. -/
theorem Model.least_parts {m : Model} {most step bounds parts} (n : m.scheme ≠ .hybrid) (p : ∀ i < most, parts i ∈ partings m.scheme (m.blocks i)) (k : Keeps most bounds (m.counts step parts)) :
    let least i := if uneven (dense (m.blocks i)) then parts i else partsOf (dense (m.blocks i)); (∀ i < most, least i ∈ partings m.scheme (m.blocks i)) ∧ Keeps most bounds (m.counts step least) := by
  have f i (lt : i < most) := by
    have := p i lt; rw [partings, if_neg n, List.mem_filter, decide_eq_true_eq] at this
    exact partsOf_least (dense (m.blocks i)) (by obtain ⟨a, b⟩ := this; simp only [List.mem_cons, List.not_mem_nil, or_false] at a; rcases a with a | a | a | a <;> rw [a] at b <;> omega) _ this.1 this.2
  refine ⟨fun i lt => ?_, k.reparted rfl fun i lt _ => ⟨fun s u => by cases s <;> first | rfl | simp at u, ?_⟩⟩
  · dsimp only; split; exacts [p i lt, by rw [partings, if_neg n, List.mem_filter, decide_eq_true_eq]; exact (f i lt).1]
  simp only [Model.counts, Cost.counts, steps]; split; exacts [⟨le_rfl, le_rfl, le_rfl⟩, (f i lt).2.imp_right (.imp_right (· ‹_›))]
end KL.Dsl
