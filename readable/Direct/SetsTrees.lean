-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the terms on trees of products are worth, before and after each step. -/
import Direct.SetsMath
import Direct.Sumcheck
import Direct.Twins.Sets
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open KL Finset Direct
variable [Setting]
/-- Numbers on (card, point, row, i). -/
abbrev Direct.Leafage := ℕ → ℕ → ℕ → ℕ → F
namespace Products.V
variable (t : Products.V) (c : ℕ) (leaf : Leafage)
def weight (is : List ℕ) : F := (t.weights.map fun q => q.2 (q.1.map (is[·]!))).prod
/-- The nodes at depth d, which are 0 in rows that don't count. -/
def nodes (d : ℕ) : Leafage := fun card j row i => t.counts row * node (leaf card j row) d i
def worth : F := ∑ card ∈ range c, ∑ j ∈ range t.points, ∑ row ∈ range t.rows, ∑ i ∈ range (t.leaves / 2 ^ t.depth),
  t.weight [card, j, row, i] * t.nodes leaf t.depth card j row i
/-- The operands of the move. -/
def children (half : ℕ) : Direct.Values := fun is => t.nodes leaf (t.depth - 1) is[0]! is[1]! is[2]! (min (t.depth + 1) 2 * is[3]! + half)
/-- The weights that a move over two children has left. -/
def Recent : Prop := t.last.coefs.length = 2 → (∀ row, onRow.V t row = Reduced.eq.V t.last 2 row * t.counts row) ∧
  ∀ i < t.leaves / 2 ^ (t.depth + 1), ∀ a < 2, onLeaf.V t (2 * i + a) = Reduced.coef.V t.last a * eqAtV t.last.points[3]! i
def Fine : Prop := 2 ^ t.depth ∣ t.leaves ∧ (∀ row, t.counts row * t.counts row = t.counts row) ∧ t.Recent
/-- Weights of the last form come from the last move. -/
def Parted : Prop := t.weights.map (·.1) = [[0, 1], [2], [3]] → ∀ card j, onPoint.V t card j = Reduced.eq.V t.last 0 card * Reduced.eq.V t.last 1 j
def Like (t' : Products.V) : Prop := t'.points = t.points ∧ t'.rows = t.rows ∧ t'.leaves = t.leaves ∧ t'.counts = t.counts ∧ t'.name = t.name ∧
  t'.first = t.first ∧ (t.Parted → t'.Parted)
def Ended : Prop := (t.depth = 0 ∧ t.weights.map (·.1) = [[0, 1], [2], [3]]) ∧ t.Recent
/-- What a move leaves of the tree. -/
def Left (r : Reduced.V) : Prop := r.coefs.length = min (t.depth + 1) 2 ∧ ∀ i < t.leaves / 2 ^ t.depth, Reduced.eq.V r 3 i = eqAtV r.points[3]! i
def lower (r : Reduced.V) : Products.V := let n := t.leaves / 2 ^ t.depth; let halves := r.coefs.length
  { t with depth := t.depth - 1, last := r, weights := [([0, 1], fun is => Reduced.eq.V r 0 is[0]! * Reduced.eq.V r 1 is[1]!),
    ([2], fun is => Reduced.eq.V r 2 is[0]! * t.counts is[0]!), ([3], clip (tops [halves * n]) (onFirst fun i => onNone
      (r.coefs.mapIdx fun half coef => ∑ j ∈ range n, (if i = halves * j + half then 1 else 0) * coef * Reduced.eq.V r 3 j).sum))] }
/-- Its leaves, among those of all names. -/
def own (leaves : ℕ → Leafage) : Leafage := fun card j => leaves t.name card (t.first + j)
theorem lowered_eq (r) : Products.lowered.V t r = pure (t.lower r) := rfl
variable {t}
theorem Like.own {t' : Products.V} (h : t.Like t') (leaves) : t'.own leaves = t.own leaves := by unfold V.own; rw [h.2.2.2.2.1, h.2.2.2.2.2.1]
theorem Fine.lower (h : t.Fine) {r} (g : t.Left r) : (t.lower r).Fine := ⟨(pow_dvd_pow 2 (Nat.sub_le ..)).trans h.1, h.2.1, fun two => ⟨fun _ => rfl, fun i hi a ha => by
  obtain ⟨n, e⟩ := g; obtain ⟨_ | ⟨x, _ | ⟨y, _ | _⟩⟩, _, _⟩ := r <;> simp [V.lower] at two
  rw [show (t.lower _).depth + 1 = t.depth by simp [V.lower] at n ⊢; omega] at hi
  have le : 2 * i + a ≤ 2 * (t.leaves / 2 ^ t.depth) - 1 := by have : i < t.leaves / 2 ^ t.depth := hi; omega
  refine .trans ?_ (congrArg _ (e i hi))
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · simp [onLeaf.V, V.lower, clip, tops, Reduced.coef.V, show 2 * i ≤ _ from le, show i < t.leaves / 2 ^ t.depth from hi, show ∀ j, 2 * i ≠ 2 * j + 1 by omega]
  · simp [onLeaf.V, V.lower, clip, tops, Reduced.coef.V, le, show i < t.leaves / 2 ^ t.depth from hi, show ∀ j, 2 * i + 1 ≠ 2 * j by omega]⟩⟩
theorem value_summand (h : t.Fine) : (Products.summand.V t c).value (t.children leaf) = t.worth c leaf := by
  simp only [Summand.V.value, Products.summand.V, stacked, List.mapIdx_cons, List.mapIdx_nil, List.map_cons, List.map_nil, overAll, worth, weight]
  refine sum_congr rfl fun card _ => sum_congr rfl fun j _ => sum_congr rfl fun row _ => sum_congr rfl fun i _ => congrArg _ ?_
  rcases e : t.depth with _ | d
  · simp [children, e]
  · simp [children, e, prod_range_succ, nodes, node_succ]
    linear_combination (node (leaf card j row) d (2 * i) * node (leaf card j row) d (2 * i + 1)) * h.2.1 row
theorem owed_summand (h : t.Fine) {r : Reduced.V} (n : r.coefs.length = min (t.depth + 1) 2) :
    r.owed (Products.summand.V t c) (t.children leaf) = (t.lower r).worth c leaf := by
  have size : t.leaves / 2 ^ (t.depth - 1) = r.coefs.length * (t.leaves / 2 ^ t.depth) := by
    obtain ⟨m, e⟩ := h.1
    rw [n, e, Nat.mul_div_cancel_left _ (by positivity)]
    rcases t.depth with _ | d; · simp
    rw [show min (d + 1 + 1) 2 = 2 by omega, pow_succ, mul_assoc, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by positivity)]
  have each (a) (ha : a ∈ range r.coefs.length) : (List.replicate r.coefs.length (([0, 1, 2, 3] : List ℕ), 1))[a]! = ([0, 1, 2, 3], 1) := by
    simp [mem_range.1 ha]
  simp only [Reduced.V.owed, Products.summand.V, ← n, List.length_replicate, worth, lower, size, sum_lots]
  rw [sum_congr rfl fun a ha => by rw [each a ha]]
  simp only [Summand.V.under, Summand.V.sizes, stacked, List.mapIdx_cons, List.mapIdx_nil, List.map_cons, List.map_nil, overAll,
    List.getElem!_cons_zero, List.getElem!_cons_succ, mul_sum]
  iterate 4 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rename_i card _ j _ row _ i hi
  refine sum_congr rfl fun a ha => ?_
  have ha := mem_range.1 ha; have hi := mem_range.1 hi
  have le : r.coefs.length * i + a ≤ r.coefs.length * (t.leaves / 2 ^ t.depth) - 1 := by
    have := Nat.mul_le_mul_left r.coefs.length hi; rw [Nat.mul_succ] at this; omega
  have pick : (r.coefs.mapIdx fun half coef => ∑ j ∈ range (t.leaves / 2 ^ t.depth),
      (if r.coefs.length * i + a = r.coefs.length * j + half then 1 else 0) * coef * Reduced.eq.V r 3 j).sum = Reduced.coef.V r a * Reduced.eq.V r 3 i := by
    unfold Reduced.coef.V
    obtain ⟨_ | ⟨x, _ | ⟨y, _ | _⟩⟩, _, _⟩ := r <;> simp at n ha ⊢
    · simp [ha, hi]
    · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · simp [hi, show ∀ j, 2 * i ≠ 2 * j + 1 by omega]
      · simp [hi, show ∀ j, 2 * i + 1 ≠ 2 * j by omega]
    · omega
  simp [weight, children, clip, tops, le, onFirst, onNone, -ite_mul, pick, nodes, ← n]
  linear_combination (-Reduced.coef.V r a * Reduced.eq.V r 0 card * Reduced.eq.V r 1 j * Reduced.eq.V r 2 row * Reduced.eq.V r 3 i *
    node (leaf card j row) (t.depth - 1) (r.coefs.length * i + a)) * h.2.1 row
theorem Ended.worth (h : t.Ended) : t.worth c leaf = ∑ card ∈ range c, ∑ j ∈ range t.points, ∑ row ∈ range t.rows, ∑ i ∈ range t.leaves,
    onPoint.V t card j * onRow.V t row * onLeaf.V t i * (t.counts row * leaf card j row i) := by
  obtain ⟨_, _, _, _, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩, _, _⟩ := t <;> replace h := h.1 <;> simp at h
  simp [V.worth, weight, h, onPoint.V, onRow.V, onLeaf.V, nodes, mul_assoc]
theorem worth_whole (name rows d) (on : ArrV) : (Products.whole.V name rows (2 ^ d) on).worth c leaf =
    ∑ card ∈ range c, ∑ row ∈ range rows, on [card, row] * node (leaf card 0 row) d 0 := by
  simp [worth, Products.whole.V, weight, nodes, log2, Nat.clog_pow]
theorem own_whole (name rows n on leaves) : (Products.whole.V name rows n on).own leaves = leaves name := by unfold own; simp [Products.whole.V]
theorem fine_whole (name rows d) (on : ArrV) : (Products.whole.V name rows (2 ^ d) on).Fine :=
  ⟨by simp [Products.whole.V, log2, Nat.clog_pow], by simp [Products.whole.V], nofun⟩
end Products.V

namespace Direct
variable (c : ℕ) (trees : List Products.V) (leaf : ℕ → Leafage)
def allWorth : F := (trees.map fun t => t.worth c (t.own leaf)).sum
def lowerAll (now : List ℕ) (left : List Reduced.V) : List Products.V :=
  trees.zipIdx.map fun q => if q.2 ∈ now then q.1.lower left[now.idxOf q.2]! else q.1
theorem sum_among {now : List ℕ} {n} (apart : now.Nodup) (lt : ∀ i ∈ now, i < n) (f : ℕ → F) :
    ∑ i ∈ range n, (if i ∈ now then f i else 0) = ∑ k ∈ range now.length, f now[k]! := by
  rw [← sum_filter, show filter (· ∈ now) (range n) = now.toFinset by ext; simpa using lt _, List.sum_toFinset _ apart, sum_map_get]
variable {trees}
theorem lowerAll_get (now left) {i} (h : i < trees.length) :
    (lowerAll trees now left)[i]! = if i ∈ now then trees[i]!.lower left[now.idxOf i]! else trees[i]! := by simp [lowerAll, h]
/-- **A move**: the summands leave the claim, and what they leave enters it. -/
theorem worth_lowerAll {now : List ℕ} {left : List Reduced.V} (fine : ∀ t ∈ trees, t.Fine) (apart : now.Nodup) (lt : ∀ i ∈ now, i < trees.length)
    (coefs : ∀ k < now.length, trees[now[k]!]!.Left left[k]!) :
    let ss := now.map fun i => Products.summand.V trees[i]! c; let Y k := trees[now[k]!]!.children (trees[now[k]!]!.own leaf)
    allWorth c (lowerAll trees now left) leaf - ∑ k ∈ range ss.length, left[k]!.owed ss[k]! (Y k) =
      allWorth c trees leaf - ∑ k ∈ range ss.length, ss[k]!.value (Y k) := by
  intro ss Y
  have f k (h : k ∈ range now.length) : trees[now[k]!]!.Fine := by
    have := lt now[k]! (by simp [mem_range.1 h]); exact fine _ (by simp only [this, getElem!_pos, List.getElem_mem])
  have s k (h : k ∈ range now.length) : ss[k]! = Products.summand.V trees[now[k]!]! c := by simp [ss, mem_range.1 h]
  rw [List.length_map, sum_congr rfl fun k h => by rw [s k h, Products.V.owed_summand c _ (f k h) (coefs k (mem_range.1 h)).1],
    sum_congr rfl fun k h => show Summand.V.value _ _ = _ by rw [s k h, Products.V.value_summand c _ (f k h)],
    ← sum_among apart lt fun i => trees[i]!.worth c (trees[i]!.own leaf),
    sum_congr rfl (g := fun k => (fun i => (trees[i]!.lower left[now.idxOf i]!).worth c (trees[i]!.own leaf)) now[k]!) fun k h => by
      simp [mem_range.1 h, apart.idxOf_getElem], ← sum_among apart lt fun i => (trees[i]!.lower left[now.idxOf i]!).worth c (trees[i]!.own leaf)]
  simp only [allWorth, sum_map_get, show (lowerAll trees now left).length = trees.length by simp [lowerAll], ← sum_sub_distrib]
  exact sum_congr rfl fun i h => by rw [lowerAll_get _ _ (mem_range.1 h)]; split <;> simp; exact sub_self _
theorem like_lowerAll {now : List ℕ} {left : List Reduced.V} (fine : ∀ t ∈ trees, t.Fine) (coefs : ∀ k < now.length, trees[now[k]!]!.Left left[k]!) :
    List.Forall₂ Products.V.Like trees (lowerAll trees now left) ∧ ∀ t ∈ lowerAll trees now left, t.Fine := by
  refine ⟨List.forall₂_iff_get.2 ⟨by simp [lowerAll], fun i _ _ => ?_⟩, List.forall_mem_map.2 fun q m => ?_⟩
  · simp only [lowerAll, List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx]; split
    exacts [⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩]
  · have := fine _ (List.fst_mem_of_mem_zipIdx m); split; swap; · exact this
    have k := List.idxOf_lt_length_iff.2 ‹_›; have := coefs _ k; have m := List.mem_zipIdx_iff_getElem?.1 m
    simp only [k, getElem!_pos, List.getElem_idxOf] at this; exact .lower ‹_› (by simpa [m] using this)
theorem like_trans {a b d : List Products.V} (h : List.Forall₂ Products.V.Like a b) (g : List.Forall₂ Products.V.Like b d) :
    List.Forall₂ Products.V.Like a d := by
  induction h generalizing d with
  | nil => exact g
  | cons x _ ih => obtain _ | ⟨y, _⟩ := g; exact .cons (by unfold Products.V.Like at *; exact ⟨by grind, by grind, by grind, by grind, by grind, by grind, y.2.2.2.2.2.2 ∘ x.2.2.2.2.2.2⟩) (ih ‹_›)
end Direct
end Readable
