-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslParts.lean: whether some choice for each layer keeps all sums under their caps. -/
namespace KL.Dsl.Parts
variable (cost : (layer choice place : Nat) → Nat) (allowed : Nat → List Nat) (cap : Nat → Nat) (places : Nat) (last : Nat → Nat)
/-- The sum at a place over the first layers. -/
def total (choice : Nat → Nat) : (layers place : Nat) → Nat
  | 0, _ => 0
  | k + 1, q => total choice k q + cost k (choice k) q
def Fits (layers : Nat) (choice : Nat → Nat) : Prop := (∀ i < layers, choice i ∈ allowed i) ∧ ∀ q < places, total cost choice layers q ≤ cap q
/-- No layer behind its last one reaches a place. -/
def ahead (k : Nat) (sums : Nat → Nat) : List Nat := (List.range places).map fun q => if last q < k then 0 else sums q
def states : Nat → List (List Nat)
  | 0 => [ahead places last 0 fun _ => 0]
  | k + 1 => ((states k).flatMap fun s => (allowed k).filterMap fun p => let sums q := s.getD q 0 + cost k p q
      if ∀ q < places, sums q ≤ cap q then some (ahead places last (k + 1) sums) else none).eraseDups
variable {cost allowed cap places last}
theorem total_congr {a b : Nat → Nat} {k q} (h : ∀ i < k, a i = b i) : total cost a k q = total cost b k q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total, total, ih fun i lt => h i (by omega), h k (by omega)]
theorem ahead_get {k sums q} (h : q < places) : (ahead places last k sums).getD q 0 = if last q < k then 0 else sums q := by simp [ahead, h]
theorem ahead_step {k} {sums more : Nat → Nat} : ahead places last (k + 1) (fun q => (ahead places last k sums).getD q 0 + more q) = ahead places last (k + 1) fun q => sums q + more q :=
  List.map_congr_left fun q m => by
    dsimp only; rw [ahead_get (List.mem_range.1 m)]; split; · rfl
    rw [if_neg (by omega)]
theorem mem_states (late : ∀ i p q, last q < i → cost i p q = 0) (k s) :
    s ∈ states cost allowed cap places last k ↔ ∃ choice, Fits cost allowed cap places k choice ∧ s = ahead places last k (total cost choice k) := by
  induction k generalizing s with
  | zero => exact List.mem_singleton.trans ⟨fun e => ⟨id, ⟨nofun, fun _ _ => Nat.zero_le _⟩, e⟩, fun ⟨_, _, e⟩ => e⟩
  | succ k ih =>
    simp only [states, List.mem_eraseDups, List.mem_flatMap, List.mem_filterMap, ih, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨_, ⟨c, ⟨a, b⟩, rfl⟩, p, m, under, rfl⟩
      have e q : total cost (fun i => if i < k then c i else p) (k + 1) q = total cost c k q + cost k p q := by
        rw [total, if_neg (Nat.lt_irrefl k), total_congr fun i lt => if_pos lt]
      refine ⟨fun i => if i < k then c i else p, ⟨fun i lt => ?_, fun q lt => ?_⟩, by rw [ahead_step, funext e]⟩
      · dsimp only; split; · exact a i ‹_›
        rwa [show i = k by omega]
      · have := under q lt; rw [ahead_get lt] at this; rw [e]; split at this
        · rw [late k p q ‹_›]; exact b q lt
        · exact this
    · rintro ⟨c, ⟨a, b⟩, rfl⟩
      refine ⟨_, ⟨c, ⟨fun i lt => a i (by omega), fun q lt => Nat.le_trans (Nat.le_add_right ..) (b q lt)⟩, rfl⟩, c k, a k (by omega), fun q lt => ?_, ahead_step⟩
      have := b q lt; rw [total] at this; rw [ahead_get lt]; split <;> omega
theorem states_iff (late : ∀ i p q, last q < i → cost i p q = 0) (k) : states cost allowed cap places last k ≠ [] ↔ ∃ choice, Fits cost allowed cap places k choice :=
  ⟨fun h => let ⟨_, m⟩ := List.exists_mem_of_ne_nil _ h; ((mem_states late ..).1 m).imp fun _ => And.left, fun ⟨c, f⟩ => List.ne_nil_of_mem ((mem_states late ..).2 ⟨c, f, rfl⟩)⟩
end KL.Dsl.Parts
