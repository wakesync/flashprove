-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The meanings of the secrets of sets, and the equations of the steps. -/
import Direct.SetsTrees
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open KL Finset Direct Products
variable [Setting]
namespace Direct
variable (c w room : ℕ) (b R : Values) (differences : List LeafV)
/-- x - v by number of the value and point; 1 behind the last set. -/
def gaps : ℕ → ℕ → F := laid (differences.map (·.shape[1]!)) fun m v j => differences[m]! [j, v]
def bitLeaves : Leafage := fun card _ row v => 1 + (gaps differences v (row / w) - 1) * b [card, row % w, v]
/-- T_k on (card, point, k). -/
def bitProducts : Values := fun l => ∏ v ∈ range room, (1 + (gaps differences v l[1]! - 1) * b [l[0]!, l[2]!, v])
def AreBits : Prop := ∀ card < c, ∀ k < w, ∀ v < room, b [card, k, v] ^ 2 - b [card, k, v] = 0
variable {c w room b R differences}
theorem worth_bits {T : Products.V} {name on} (like : (whole.V name (2 * w) room on).Like T) (ended : T.Ended) (fits : (differences.map (·.shape[1]!)).sum ≤ room) :
    let ones (first n : ℕ) := ∑ card ∈ range c, ∑ row ∈ range (2 * w), ∑ v ∈ range n, onPoint.V T card 0 * onRow.V T row * onLeaf.V T (first + v)
    let sizes := differences.map (·.shape[1]!)
    ((differences.zip (sizes.scanl (· + ·) 0)).map fun x => (∑ card ∈ range c, ∑ j ∈ range 2, ∑ k ∈ range w, ∑ v ∈ range x.1.shape[1]!,
      onPoint.V T card 0 * onRow.V T (w * j + k) * onLeaf.V T (x.2 + v) * (x.1 [j, v] - 1) * b [card, k, x.2 + v]) + ones x.2 x.1.shape[1]!).sum +
      ones sizes.sum (T.leaves - sizes.sum) = T.worth c (bitLeaves w b differences) := by
  intro ones sizes
  obtain ⟨p, r, l, k, -⟩ := like
  have out (n) (f : ℕ → ℕ → ℕ → F) : ∑ card ∈ range c, ∑ row ∈ range (2 * w), ∑ v ∈ range n, f card row v =
      ∑ v ∈ range n, ∑ card ∈ range c, ∑ row ∈ range (2 * w), f card row v := by simp only [sum_comm (s := range (2 * w))]; exact sum_comm
  simp only [ended.worth, p, r, l, k, whole.V, range_one, sum_singleton, Pi.one_apply, one_mul, bitLeaves, gaps]
  rw [out, sum_laid (fun v (y : ℕ → F) => ∑ card ∈ range c, ∑ row ∈ range (2 * w),
    onPoint.V T card 0 * onRow.V T row * onLeaf.V T v * (1 + (y (row / w) - 1) * b [card, row % w, v])) _ fits, sum_map_get]
  congr 1; swap; · simp [ones, out, sizes]
  refine sum_congr (by simp [sizes]) fun m hm => ?_
  have hm : m < differences.length := by simpa using hm
  rw [show (differences.zip (sizes.scanl (· + ·) 0))[m]! = (differences[m]!, (sizes.take m).sum) by
    rw [← scanl_get _ (by simp [sizes]; omega)]; simp [sizes, hm, hm.le], ← out]
  simp only [ones, mul_comm 2 w, sum_lots, ← sum_add_distrib, show (differences.map (·.shape[1]!))[m]! = differences[m]!.shape[1]! by simp [hm]]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun j _ => sum_congr rfl fun k hk => sum_congr rfl fun _ _ => ?_
  have hk := mem_range.1 hk
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]; simp only [sizes]; ring
/-- The summand R_(k+1)^2 T_k, its operands, and what it leaves. -/
def stepSummand (c w : ℕ) (steps : ArrV) : Summand.V :=
  ⟨stacked [c, 2, w], [([0, 1, 2], steps)], [([0, 1, 2], 2), ([0, 1, 2], 1)], false, none, true⟩
def stepOperands (R T : Values) (i : ℕ) : Values := if i = 0 then fun l => R [l[0]!, l[1]!, 1 + l[2]!] else T
theorem value_step (steps : ArrV) (T) : (stepSummand c w steps).value (stepOperands R T) =
    ∑ card ∈ range c, ∑ j ∈ range 2, ∑ k ∈ range w, steps [card, j, k] * (R [card, j, 1 + k] ^ 2 * T [card, j, k]) := by
  simp [Summand.V.value, stepSummand, stepOperands, stacked, overAll, prod_range_succ]
theorem owed_step (steps : ArrV) (r : Reduced.V) (name d) : let point card j k := Reduced.eq.V r 0 card * Reduced.eq.V r 1 j * Reduced.eq.V r 2 k
    r.owed (stepSummand c w steps) (stepOperands R (bitProducts (2 ^ d) b differences)) =
      ∑ card ∈ range c, ∑ j ∈ range 2, ∑ k ∈ range w, Reduced.coef.V r 0 * point card j k * R [card, j, 1 + k] +
      (whole.V name (2 * w) (2 ^ d) ⟨[c, 2 * w], clip (tops [c, 2 * w]) (onFirst fun card => onFirst fun row => onNone (∑ j ∈ range 2, ∑ k ∈ range w,
        (if row = w * j + k then 1 else 0) * Reduced.coef.V r 1 * point card j k))⟩).worth c (bitLeaves w b differences) := by
  intro point
  rw [Reduced.V.owed, show (stepSummand c w steps).unknown.length = 1 + 1 from rfl, sum_range_succ, range_one, sum_singleton]
  simp only [stepSummand, V.worth_whole,
    Summand.V.under, Summand.V.sizes, stacked, List.mapIdx_cons, List.mapIdx_nil, List.map_cons, List.map_nil, overAll,
    List.getElem!_cons_zero, List.getElem!_cons_succ, mul_sum, mul_comm 2 w, sum_lots]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun card hc => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  · simp [stepOperands, point]; ring
  have hk := mem_range.1 hk; have hj := mem_range.1 hj; have hc := mem_range.1 hc
  have : w * j + k ≤ w * 2 - 1 := by have := Nat.mul_le_mul_left w hj; rw [Nat.mul_succ] at this; omega
  rw [clip, if_pos (by simp [tops]; omega), onFirst, onFirst, onNone, sum_eq_single_of_mem j (mem_range.2 hj) fun i hi ne => sum_eq_zero fun l hl => by
    have := mem_range.1 hl; have := mem_range.1 hi
    rw [if_neg (by interval_cases i <;> interval_cases j <;> omega)]; simp]
  simp [stepOperands, point, hk, node_whole, bitProducts, bitLeaves, Nat.mod_eq_of_lt hk, Nat.mul_add_div (show 0 < w by omega), Nat.div_eq_of_lt hk]
  ring
/-- The constraints under their coins, and the terms that the claim gains for them. -/
theorem batched (first steps last onValue onBit : ArrV) (T squares : Values) (sq : ∀ l, squares l = b l ^ 2) (leaf name d) :
    let each (b : Values) := ∑ card ∈ range c, ∑ k ∈ range w, ∑ v ∈ range room, onBit [card, k] * onValue [v] * b [card, k, v]
    overAll [c, 2] (fun l => first l * (1 - R (l ++ [w]))) + overAll [c, 2, w] (fun l => steps l * (stepOperands R T 0 l ^ 2 * T l - R l)) +
      overAll [c, 2] (fun l => last l * (node (leaf l[0]! 0 l[1]!) d 0 - R (l ++ [0]))) +
      overAll [c, w] (fun l => onBit l * ∑ v ∈ range room, onValue [v] * (b (l ++ [v]) ^ 2 - b (l ++ [v]))) =
    each squares + -each b + ∑ card ∈ range c, ∑ j ∈ range 2, first [card, j] + -(∑ card ∈ range c, ∑ j ∈ range 2,
      (first [card, j] * R [card, j, w] + last [card, j] * R [card, j, 0] + ∑ k ∈ range w, steps [card, j, k] * R [card, j, k])) +
      (stepSummand c w steps).value (stepOperands R T) + (whole.V name 2 (2 ^ d) last).worth c leaf := by
  simp [value_step, V.worth_whole, overAll, stepOperands, sq, mul_sub, mul_sum, sum_sub_distrib, sum_add_distrib, mul_assoc]; ring
/-- What the batched constraints say. -/
theorem counts_product (bits : AreBits c w room b) {card} (h : card < c) (j) :
    powers w (bitProducts room b differences [card, j, ·]) 0 = ∏ v ∈ range room, gaps differences v j ^ tally w (b [card, ·, v]) :=
  powers_counts (b := (b [card, ·, ·])) (gaps differences · j) fun k hk v hv => by
    simpa [sub_eq_zero, sq, mul_eq_left₀, mul_right_eq_self₀, or_comm] using bits card h k hk v hv
end Direct

/-! ## Members -/
namespace Member
variable (x : Member)
def place (row i : ℕ) : ℕ := if x.roots ≠ 2 ^ log2 x.roots ∧ x.rows > x.roots then x.rows * i + row else x.roots * row + i
def root (leaf : Leafage) (i card j : ℕ) : F := if x.roots ≠ 2 ^ log2 x.roots ∧ x.rows > x.roots
  then node (leaf card j (i % x.rows)) x.depth (i / x.rows) else node (leaf card j (i / x.roots)) x.depth (i % x.roots)
@[to_additive] theorem prod_place {M : Type} [CommMonoid M] (leaf : Leafage) (G : ℕ → (ℕ → ℕ → F) → M) :
    ∏ i ∈ range (x.rows * x.roots), G i (x.root leaf i) =
      ∏ row ∈ range x.rows, ∏ i ∈ range x.roots, G (x.place row i) fun card j => node (leaf card j row) x.depth i := by
  unfold root place; split
  on_goal 1 => rw [prod_comm]
  on_goal 2 => rw [mul_comm]
  all_goals
    rw [prod_lots]
    refine prod_congr rfl fun _ _ => prod_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
theorem dvd : 2 ^ x.depth ∣ x.columns := by
  unfold depth
  generalize e : List.takeWhile _ _ = l
  rcases n : l.length with _ | d; · simp
  have m : d ∈ l := by
    have := (e ▸ List.takeWhile_prefix _ : l <+: List.range 12).getElem (i := d) (by omega)
    rw [List.getElem_range] at this; exact this ▸ List.getElem_mem _
  rw [← e] at m; have := List.mem_takeWhile_imp m
  exact (of_decide_eq_true this).1
theorem fine_trees (name factors first) : (trees.V x name factors first).Fine := ⟨x.dvd, by simp [trees.V], nofun⟩
end Member
namespace Direct
instance : Inhabited Member := ⟨0, 0⟩
variable (c : ℕ) (members : List Member) (leaf : ℕ → Leafage)
/-- The members' roots by number, card and point, and then ones. -/
def roots : ℕ → ℕ → ℕ → F := laid (members.map fun x => x.rows * x.roots) fun m => members[m]!.root (leaf (2 + m))
variable {members} {n : ℕ} (fits : (members.map fun x => x.rows * x.roots).sum ≤ n)
include fits
theorem prod_roots (card j) : ∏ i ∈ range n, roots members leaf i card j =
    ∏ m ∈ range members.length, ∏ row ∈ range members[m]!.rows, ∏ i ∈ range members[m]!.columns, leaf (2 + m) card j row i := by
  rw [← prod_apply, ← prod_apply, roots, prod_laid _ fits, List.length_map]
  simp only [prod_apply]
  refine prod_congr rfl fun m hm => ?_
  rw [show (members.map fun x => x.rows * x.roots)[m]! = members[m]!.rows * members[m]!.roots by simp [mem_range.1 hm],
    Member.prod_place _ _ fun _ y => y card j]
  exact prod_congr rfl fun _ _ => prod_node _ (Member.dvd _)
theorem worth_roots {t : Products.V} {name on} (like : (whole.V name 2 n on).Like t) (ended : t.Ended) : let sizes := members.map fun x => x.rows * x.roots
    t.worth c (fun card _ j i => -roots members leaf i card j) =
      allWorth c ((members.zipIdx 2).zipWith (fun q => Member.trees.V q.1 q.2 t) (sizes.scanl (· + ·) 0)) leaf +
      ∑ card ∈ range c, ∑ j ∈ range 2, ∑ i ∈ range (n - sizes.sum), -onPoint.V t card 0 * onRow.V t j * onLeaf.V t (sizes.sum + i) := by
  intro sizes
  obtain ⟨p, r, l, k, -⟩ := like
  have out (n) (f : ℕ → ℕ → ℕ → F) : ∑ card ∈ range c, ∑ row ∈ range 2, ∑ v ∈ range n, f card row v =
      ∑ v ∈ range n, ∑ card ∈ range c, ∑ row ∈ range 2, f card row v := by simp only [sum_comm (s := range 2)]; exact sum_comm
  simp only [ended.worth, p, r, l, k, whole.V, range_one, sum_singleton, Pi.one_apply, one_mul, roots]
  rw [out, sum_laid (fun v (y : ℕ → ℕ → F) => ∑ card ∈ range c, ∑ row ∈ range 2, onPoint.V t card 0 * onRow.V t row * onLeaf.V t v * -y card row) _ fits, out, allWorth, sum_map_get (M := F)]
  congr 1; swap; · simp [sizes]
  refine sum_congr (by simp [sizes]) fun m hm => ?_
  have hm : m < members.length := by simpa [sizes] using hm
  rw [show ((members.zipIdx 2).zipWith (fun q => Member.trees.V q.1 q.2 t) (sizes.scanl (· + ·) 0))[m]! = Member.trees.V members[m]! (2 + m) t (sizes.take m).sum by
    rw [← scanl_get _ (by simp [sizes]; omega)]; simp [sizes, hm, hm.le],
    show (members.map fun x => x.rows * x.roots)[m]! = members[m]!.rows * members[m]!.roots by simp [hm],
    Member.sum_place _ _ fun i y => ∑ card ∈ range c, ∑ row ∈ range 2, onPoint.V t card 0 * onRow.V t row * onLeaf.V t (_ + i) * -y card row, V.worth]
  simp only [Member.trees.V, out members[m]!.rows]
  refine sum_congr rfl fun _ _ => Eq.symm ((out _ _).trans ?_)
  simp [V.weight, V.own, V.nodes, Member.place, Member.roots, sizes]
omit fits
/-- Trees for one point each. -/
theorem worth_apart (x : Member) (name factors first) : let t := Member.trees.V x name factors first
    allWorth c (Products.apart.V t) leaf = t.worth c (t.own leaf) ∧
    ∀ q ∈ Products.apart.V t, q.Fine ∧ q.rows = x.rows ∧ q.leaves = x.columns ∧ q.counts = 1 ∧ q.name = name ∧ q.Parted := by
  intro t
  have := x.fine_trees name factors first
  unfold Products.apart.V; split
  · simpa [t, allWorth] using ⟨this, rfl, rfl, rfl, rfl, nofun⟩
  · refine ⟨?_, by simpa using ⟨⟨this, rfl, rfl, rfl, rfl, nofun⟩, this, rfl, rfl, rfl, rfl, nofun⟩⟩
    simp [t, allWorth, V.own, Member.trees.V, V.worth, V.weight, V.nodes, onPoint.V, sum_range_succ _ 1, sum_add_distrib]
end Direct
end Readable
