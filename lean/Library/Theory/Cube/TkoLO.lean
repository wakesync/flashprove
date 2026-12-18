-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/TkoLO.lean: Littlewood-Offord in a field where 1, ..., 256 are not zero, by moving one point.
For a set A of a values (a + k <= 256), the subset sums of k non-zero elements fall in A at most loS k a times,
the sum of the a middle binomial coefficients of row k; loS k 1 = C(k, k/2).
-/
import Theory.Cube.Defs

set_option autoImplicit false

namespace Cube
open Finset
open scoped Classical

/-- Whether C(k, i) is one of the a middle coefficients of row k. -/
def loInd (k a i : ℕ) : ℕ := if k < 2 * i + a ∧ 2 * i ≤ k + a then 1 else 0

/-- The sum of the a middle binomial coefficients of row k. -/
def loS (k a : ℕ) : ℕ := ∑ i ∈ range (k + 1), loInd k a i * k.choose i

theorem loS_zero (a : ℕ) : loS 0 a = min a 1 := by
  unfold loS loInd
  rcases a with _ | a <;> simp

theorem loS_succ (k a : ℕ) : loS (k + 1) (a + 1) = loS k (a + 2) + loS k a := by
  have hL : loS (k + 1) (a + 1) =
      ∑ i ∈ range (k + 1), (loInd (k + 1) (a + 1) (i + 1) + loInd (k + 1) (a + 1) i) * k.choose i := by
    unfold loS
    rw [sum_range_succ']
    simp only [Nat.choose_succ_succ', mul_add, sum_add_distrib, Nat.choose_zero_right, mul_one]
    rw [sum_range_succ (fun i => loInd (k + 1) (a + 1) (i + 1) * k.choose (i + 1)), Nat.choose_succ_self, mul_zero,
      add_zero]
    simp only [add_mul, sum_add_distrib]
    rw [sum_range_succ' (fun i => loInd (k + 1) (a + 1) i * k.choose i), Nat.choose_zero_right, mul_one]
    ring
  rw [hL]
  unfold loS
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul]
  congr 1
  unfold loInd
  split_ifs <;> omega

theorem loS_one (k : ℕ) : loS k 1 = k.choose (k / 2) := by
  unfold loS
  rw [sum_eq_single ((k + 1) / 2)]
  · unfold loInd
    rw [if_pos (by omega), one_mul]
    have h := Nat.choose_symm (n := k) (k := (k + 1) / 2) (by omega)
    rw [← h]
    congr 1
    omega
  · intro i _ hi
    unfold loInd
    rw [if_neg (by omega), zero_mul]
  · intro h
    simp only [mem_range] at h
    omega

variable {F : Type} [Field F]

/-- How many subsets of the k elements y have their sum in B. -/
noncomputable def cnt {k : ℕ} (y : Fin k → F) (B : Finset F) : ℕ :=
  #{ε : Fin k → Bool | (∑ j, if ε j then y j else 0) ∈ B}

theorem cnt_succ {k : ℕ} (y : Fin (k + 1) → F) (B : Finset F) :
    cnt y B = cnt (Fin.tail y) (B.image (· - y 0)) + cnt (Fin.tail y) B := by
  unfold cnt
  simp only [card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  · refine sum_congr rfl fun g _ => ?_
    have hm : ∀ s : F, s ∈ B.image (· - y 0) ↔ s + y 0 ∈ B := by
      intro s
      simp only [mem_image]
      constructor
      · rintro ⟨b, hb, rfl⟩
        simpa using hb
      · intro hs
        exact ⟨_, hs, by ring⟩
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true, hm, Fin.tail]
    rw [add_comm (y 0)]
  · refine sum_congr rfl fun g _ => ?_
    simp [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

theorem cnt_insert {k : ℕ} (y : Fin k → F) {A : Finset F} {z : F} (hz : z ∉ A) :
    cnt y (insert z A) = cnt y A + cnt y {z} := by
  unfold cnt
  simp only [card_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ε _ => ?_
  by_cases h1 : (∑ j, if ε j then y j else 0) = z
  · rw [h1]
    simp [hz]
  · simp [h1]

/-- A finite set with fewer than 256 points is not carried into itself by a shift by y ≠ 0. -/
theorem shift_ne (hF : BigChar F) {y : F} (hy : y ≠ 0) {A : Finset F} (hA : #A < 256) (hne : A.Nonempty) :
    A.image (· - y) ≠ A := by
  intro h
  obtain ⟨z, hz⟩ := hne
  have hmem : ∀ n : ℕ, z - n * y ∈ A := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [← h]
      exact mem_image.2 ⟨_, ih, by push_cast; ring⟩
  have hinj : Set.InjOn (fun n : ℕ => z - n * y) (range 256 : Finset ℕ) := by
    intro m hm n hn hmn
    simp only [coe_range, Set.mem_Iio] at hm hn
    simp only at hmn
    have hmn' : ((m : F) - n) * y = 0 := by linear_combination -hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have := hF (n - m) (by omega) (by omega)
      apply this
      rw [Nat.cast_sub h1.le]
      have := mul_eq_zero.1 hmn'
      rcases this with h2 | h2
      · linear_combination -h2
      · exact absurd h2 hy
    · have := hF (m - n) (by omega) (by omega)
      apply this
      rw [Nat.cast_sub h1.le]
      rcases mul_eq_zero.1 hmn' with h2 | h2
      · exact h2
      · exact absurd h2 hy
  have hsub : (range 256).image (fun n : ℕ => z - n * y) ⊆ A := by
    intro w hw
    obtain ⟨n, -, rfl⟩ := mem_image.1 hw
    exact hmem n
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  omega

/-- **Littlewood-Offord, for a set.** -/
theorem lo_fin (hF : BigChar F) : ∀ (k : ℕ) (y : Fin k → F), (∀ j, y j ≠ 0) → ∀ A : Finset F, #A + k ≤ 256 →
    cnt y A ≤ loS k #A := by
  intro k
  induction k with
  | zero =>
    intro y _ A _
    rw [loS_zero]
    unfold cnt
    by_cases h : (0 : F) ∈ A
    · have h1 : 0 < #A := card_pos.2 ⟨0, h⟩
      have : #{ε : Fin 0 → Bool | (∑ j, if ε j then y j else 0) ∈ A} ≤ 1 := by
        calc _ ≤ #(univ : Finset (Fin 0 → Bool)) := card_filter_le _ _
          _ = 1 := by simp
      omega
    · simp [h]
  | succ k ih =>
    intro y hy A hA
    rw [cnt_succ]
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp [cnt]
    obtain ⟨a, ha⟩ : ∃ a, #A = a + 1 := ⟨#A - 1, by have := hne.card_pos; omega⟩
    rw [ha, loS_succ]
    have hy' : ∀ j, Fin.tail y j ≠ 0 := fun j => hy _
    have hB : #(A.image (· - y 0)) = #A := card_image_of_injective _ (sub_left_injective)
    have hBA : ¬ A.image (· - y 0) ⊆ A := fun hs =>
      shift_ne hF (hy 0) (by omega) hne (eq_of_subset_of_card_le hs (by omega))
    obtain ⟨z, hzB, hzA⟩ := not_subset.1 hBA
    have e1 := cnt_insert (Fin.tail y) hzA
    have e2 := cnt_insert (Fin.tail y) (A := (A.image (· - y 0)).erase z) (z := z) (notMem_erase z _)
    rw [insert_erase hzB] at e2
    have h1 := ih (Fin.tail y) hy' (insert z A) (by rw [card_insert_of_notMem hzA]; omega)
    have h2 := ih (Fin.tail y) hy' ((A.image (· - y 0)).erase z) (by rw [card_erase_of_mem hzB]; omega)
    rw [card_insert_of_notMem hzA, ha, show a + 1 + 1 = a + 2 from rfl] at h1
    rw [card_erase_of_mem hzB, hB, ha, Nat.add_sub_cancel] at h2
    omega

/-- The same count over any finite index type. -/
theorem cnt_equiv {J : Type} [Fintype J] [DecidableEq J] {k : ℕ} (e : J ≃ Fin k) (y : J → F) (B : Finset F) :
    #{ε : J → Bool | (∑ j, if ε j then y j else 0) ∈ B} = cnt (y ∘ e.symm) B := by
  unfold cnt
  refine card_bij' (fun ε _ => ε ∘ e.symm) (fun g _ => g ∘ e) ?_ ?_ ?_ ?_
  · intro ε hε
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hε ⊢
    convert hε using 1
    convert e.symm.sum_comp (fun j => if ε j then y j else 0) using 1
  · intro g hg
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hg ⊢
    have := e.sum_comp (fun i => if g i then y (e.symm i) else 0)
    simp only [Equiv.symm_apply_apply] at this
    convert hg using 1
  · intro ε _
    funext j
    simp
  · intro g _
    funext i
    simp

end Cube
