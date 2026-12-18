-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsCheck.lean: checks on numbers for a curve's size and for the reach of a head. -/
import KL.IntsFillLine
import KL.WordSort
namespace KL.Ints
open Finset Spec

/-! ## A curve, by blocks of arguments that differ in their low bits alone -/

def total : List (ℕ × ℕ) → ℤ | [] => 0 | (bits, step) :: more => 2 ^ step * (2 ^ bits - 1) + total more
theorem same_low {m : ℕ} {y : ℤ} (hy : 0 ≤ y ∧ y < 2 ^ m) : ∀ (l : List (ℕ × ℕ)) (j : ℤ), (∀ q ∈ l, m ≤ q.2) → (∃ j', left l (2 ^ m * j) = 2 ^ m * j' ∧ left l (2 ^ m * j + y) = 2 ^ m * j' + y) ∧ stepBit l (2 ^ m * j + y) = stepBit l (2 ^ m * j)
  | [], j, _ => ⟨⟨j, rfl, rfl⟩, rfl⟩
  | (bits, step) :: more, j, h => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (h _ (.head _))
    have p : (0 : ℤ) < 2 ^ m := by positivity
    have e : taken bits (m + d) (2 ^ m * j + y) = taken bits (m + d) (2 ^ m * j) := by
      simp only [taken, pow_add, ← Int.ediv_ediv_of_nonneg p.le]; rw [add_comm, Int.add_mul_ediv_left _ _ p.ne', Int.ediv_eq_zero_of_lt hy.1 hy.2, Int.mul_ediv_cancel_left _ p.ne', zero_add]
    have := same_low hy more (j - 2 ^ d * taken bits (m + d) (2 ^ m * j)) fun q g => h q (.tail _ g)
    refine ⟨?_, funext fun k => ?_⟩ <;> simp only [left, stepBit, e] <;> rw [show ∀ t, 2 ^ m * j + y - 2 ^ (m + d) * t = 2 ^ m * (j - 2 ^ d * t) + y from fun _ => by ring, show ∀ t, 2 ^ m * j - 2 ^ (m + d) * t = 2 ^ m * (j - 2 ^ d * t) from fun _ => by ring]
    exacts [this.1, by rw [this.2]]
theorem total_nonneg : ∀ l, 0 ≤ total l | [] => le_rfl | (b, _) :: l => add_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 (one_le_pow₀ (by norm_num)))) (total_nonneg l)
theorem same_far {y : ℤ} (hy : 0 ≤ y) : ∀ l : List (ℕ × ℕ), left l (total l + y) = y ∧ stepBit l (total l + y) = stepBit l (total l)
  | [] => ⟨zero_add _, rfl⟩
  | (bits, step) :: more => by
    have e (y : ℤ) (hy : 0 ≤ y) : taken bits step (total ((bits, step) :: more) + y) = 2 ^ bits - 1 :=
      min_eq_right ((Int.le_ediv_iff_mul_le (by positivity)).2 (by have := total_nonneg more; rw [total]; linarith))
    have e0 := e 0 le_rfl
    rw [add_zero] at e0
    refine ⟨?_, funext fun k => ?_⟩ <;> simp only [left, stepBit, e y hy, e0] <;> simp only [total, add_assoc, add_sub_cancel_left, same_far hy more]
def formAt (c : ℕ → ℕ → ℤ) (p : ℕ → ℤ) (f : ℕ) : ℤ := c f 0 + ∑ k ∈ range 42, c f (k + 1) * p k
/-- On both sides, with these planes from m on. -/
def blockOk (c : ℕ → ℕ → ℤ) (C : ℤ) (m : ℕ) (z : ℤ) : Bool := let a := Array.ofFn (n := 42) fun k => sizePlane stages z k
  decide (∀ k < m, c 1 (k + 1) = 0) && [fun k => a.getD k 0, fun k => 1 - a.getD k 0].all fun p => let b := formAt c p 1
    |formAt c p 0 * b + formAt c p 2 + ∑ k ∈ range m, (min 0 (c 0 (k + 1) * b + c 2 (k + 1)) - (c 0 (k + 1) * b + c 2 (k + 1)) * p k)| ≤ C ∧
    |formAt c p 0 * b + formAt c p 2 + ∑ k ∈ range m, (max 0 (c 0 (k + 1) * b + c 2 (k + 1)) - (c 0 (k + 1) * b + c 2 (k + 1)) * p k)| ≤ C
def curveOk (c : ℕ → ℕ → ℤ) (C R : ℤ) : Bool := let m := min 27 ((R - 2785280).toNat.log2 - 6)
  decide (∀ j : ℕ, j < 85 → blockOk c C 15 (2 ^ 15 * j)) && decide (∀ j ≤ ((R - 2785280) / 2 ^ m).toNat, blockOk c C m (2785280 + 2 ^ m * j))
variable {c : ℕ → ℕ → ℤ} {C : ℤ} {m : ℕ}

/-! ## A matrix that lengthens no row by much: most - gram is root root^T plus a matrix whose diagonal outweighs the rest -/

def outweighs (n : ℕ) (most : ℤ) (gram root : ℕ → ℕ → ℤ) : Bool := ∀ i < n, let E j := (if i = j then most else 0) - gram i j - ∑ k ∈ range n, root i k * root j k
  ∑ j ∈ range n, (if j = i then 0 else |E j|) ≤ E i
theorem stretch {ι : Type} {n most gram root} {s : Finset ι} {Y : ℕ → ι → ℤ} (h : outweighs n most gram root = true) (hg : ∀ i < n, ∀ j < n, gram i j = ∑ k ∈ s, Y i k * Y j k) (h0 : 0 ≤ most) (x : ι → ℤ) :
    ∑ i ∈ range n, (∑ k ∈ s, x k * Y i k) ^ 2 ≤ most * ∑ k ∈ s, x k ^ 2 := by
  set y := fun i => ∑ k ∈ s, x k * Y i k with hy
  let E i j := (if i = j then most else 0) - gram i j - ∑ k ∈ range n, root i k * root j k
  have sym (i) (hi : i ∈ range n) (j) (hj : j ∈ range n) : E j i = E i j := by simp only [E, hg _ (mem_range.1 hi) _ (mem_range.1 hj), hg _ (mem_range.1 hj) _ (mem_range.1 hi), mul_comm, eq_comm]
  have sq {κ : Type} (t : Finset κ) (A : ℕ → κ → ℤ) : ∑ i ∈ range n, ∑ j ∈ range n, (∑ k ∈ t, A i k * A j k) * (y i * y j) = ∑ k ∈ t, (∑ i ∈ range n, A i k * y i) ^ 2 := by
    simp only [sum_mul, pow_two, mul_sum]
    exact (sum_congr rfl fun _ _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))
  have pos : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, E i j * (y i * y j) := by
    let F i j := if j = i then 0 else |E i j|
    have a : ∑ i ∈ range n, ∑ j ∈ range n, F i j * y j ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, F i j * y i ^ 2 :=
      sum_comm.trans (sum_congr rfl fun i hi => sum_congr rfl fun j hj => by simp only [F, sym i hi j hj, eq_comm])
    have b : ∑ i ∈ range n, ∑ j ∈ range n, F i j * y i ^ 2 ≤ ∑ i ∈ range n, E i i * y i ^ 2 := sum_le_sum fun i hi => by
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (of_decide_eq_true h i (mem_range.1 hi)) (sq_nonneg _)
    have c : ∑ i ∈ range n, (2 * (E i i * y i ^ 2) - (∑ j ∈ range n, F i j * y i ^ 2 + ∑ j ∈ range n, F i j * y j ^ 2)) ≤ ∑ i ∈ range n, 2 * ∑ j ∈ range n, E i j * (y i * y j) := sum_le_sum fun i hi => by
      rw [mul_sum, ← sum_add_distrib, show 2 * (E i i * y i ^ 2) = ∑ j ∈ range n, if j = i then 2 * (E i i * y i ^ 2) else 0 by rw [sum_ite_eq', if_pos hi], ← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      simp only [F]; split
      · subst j; linarith
      · rcases abs_cases (E i j) with g | g <;> rw [g.1] <;> nlinarith [mul_nonneg (abs_nonneg (E i j)) (sq_nonneg (y i + y j)), mul_nonneg (abs_nonneg (E i j)) (sq_nonneg (y i - y j)), g.1]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at c; linarith
  have e : ∑ i ∈ range n, ∑ j ∈ range n, E i j * (y i * y j) = most * ∑ i ∈ range n, y i ^ 2 - ∑ k ∈ s, (∑ i ∈ range n, Y i k * y i) ^ 2 - ∑ k ∈ range n, (∑ i ∈ range n, root i k * y i) ^ 2 := by
    rw [← sq, ← sq, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [show most * y i ^ 2 = ∑ j ∈ range n, (if i = j then most else 0) * (y i * y j) by simp [mem_range.1 hi, pow_two], ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j hj => by simp only [E, hg _ (mem_range.1 hi) _ (mem_range.1 hj)]; ring
  have c := sum_mul_sq_le_sq_mul_sq s x fun k => ∑ i ∈ range n, Y i k * y i
  rw [show ∑ k ∈ s, x k * ∑ i ∈ range n, Y i k * y i = ∑ i ∈ range n, y i ^ 2 by
    simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [pow_two]; nth_rw 2 [hy]; rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring] at c
  have r := sum_nonneg (s := range n) fun k _ => sq_nonneg (∑ i ∈ range n, root i k * y i)
  have x0 := sum_nonneg (s := s) fun k _ => sq_nonneg (x k)
  rcases (sum_nonneg (s := range n) fun i _ => sq_nonneg (y i)).eq_or_lt with g | g
  · exact g ▸ mul_nonneg h0 x0
  · exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_left (show ∑ k ∈ s, (∑ i ∈ range n, Y i k * y i) ^ 2 ≤ most * ∑ i ∈ range n, y i ^ 2 by linarith) x0]) g
/-- Entries are kept with 65536 added, and the sum is taken modulo 2^64. -/
def dotLow (y : @& Array UInt32) (a b : UInt64) : ℕ → UInt64 → UInt64
  | 0, s => s
  | n + 1, s => dotLow y (a + 1) (b + 1) n (s + ((Run.rd y a 0).toUInt64 - 65536) * ((Run.rd y b 0).toUInt64 - 65536))
def asInt (r : UInt64) : ℤ := (r + 9223372036854775808).toNat - 2 ^ 63
end KL.Ints
