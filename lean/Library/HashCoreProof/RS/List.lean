-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/RS/List.lean: the Johnson count. Sets of one size that meet little are few.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.NormNum
namespace HashCore.RS
open Finset

/-- L sets of at least a places among n, two of which share at most r places:
L a² ≤ n (a + (L - 1) r). -/
theorem johnson_count {ι α : Type} [DecidableEq ι] [DecidableEq α] (s : Finset ι) (A : ι → Finset α)
    (U : Finset α) {a r : ℕ} (hU : ∀ i ∈ s, A i ⊆ U) (ha : ∀ i ∈ s, a ≤ #(A i))
    (hr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → #(A i ∩ A j) ≤ r) :
    #s * a ^ 2 ≤ #U * (a + (#s - 1) * r) := by
  have hB : ∀ i, ∃ B : Finset α, (i ∈ s → B ⊆ A i ∧ #B = a) := fun i => by
    by_cases c : i ∈ s
    · obtain ⟨B, h1, h2⟩ := exists_subset_card_eq (ha i c)
      exact ⟨B, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h c⟩
  choose B hB using hB
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let d : α → ℕ := fun x => #{i ∈ s | x ∈ B i}
  have hBU : ∀ i ∈ s, B i ⊆ U := fun i hi => (hB i hi).1.trans (hU i hi)
  have h1 : ∑ x ∈ U, d x = #s * a := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := s) fun x i => x ∈ B i
    simp only [bipartiteAbove, bipartiteBelow] at this
    refine this.trans ?_
    calc _ = ∑ _i ∈ s, a := sum_congr rfl fun i hi => by
          rw [filter_mem_eq_inter, inter_eq_right.2 (hBU i hi), (hB i hi).2]
      _ = _ := by simp
  have h2 : ∑ x ∈ U, d x ^ 2 ≤ #s * a + #s * (#s - 1) * r := by
    have e : ∀ x, d x ^ 2 = #{ij ∈ s ×ˢ s | x ∈ B ij.1 ∧ x ∈ B ij.2} := fun x => by
      rw [sq, ← card_product]
      congr 1
      ext ⟨i, j⟩
      simp only [mem_product, mem_filter]
      tauto
    simp only [e]
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := s ×ˢ s)
      fun x ij => x ∈ B ij.1 ∧ x ∈ B ij.2
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this]
    calc _ ≤ ∑ ij ∈ s ×ˢ s, (if ij.1 = ij.2 then a else r) := sum_le_sum fun ij hij => by
          obtain ⟨hi, hj⟩ := mem_product.1 hij
          split
          · next c =>
            rw [← (hB _ hi).2]
            exact card_le_card fun x hx => (mem_filter.1 hx).2.1
          · next c =>
            refine le_trans (card_le_card fun x hx => ?_) (hr _ hi _ hj c)
            have := (mem_filter.1 hx).2
            exact mem_inter.2 ⟨(hB _ hi).1 this.1, (hB _ hj).1 this.2⟩
      _ = ∑ i ∈ s, (a + (#s - 1) * r) := by
          rw [sum_product]
          refine sum_congr rfl fun i hi => ?_
          rw [← add_sum_erase s _ hi]
          simp only [if_true]
          congr 1
          rw [sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj).symm, sum_const, card_erase_of_mem hi,
            smul_eq_mul]
      _ = _ := by rw [sum_const, smul_eq_mul]; ring
  have h3 : (∑ x ∈ U, d x) ^ 2 ≤ #U * ∑ x ∈ U, d x ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [h1] at h3
  have hp : 0 < #s := hne.card_pos
  have h4 := h3.trans (Nat.mul_le_mul_left _ h2)
  refine Nat.le_of_mul_le_mul_left ?_ hp
  calc #s * (#s * a ^ 2) = (#s * a) ^ 2 := by ring
    _ ≤ _ := h4
    _ = _ := by ring

end HashCore.RS
