-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/Offord.lean: Littlewood-Offord in a field of large characteristic; three vertices of a cube.
-/
import Theory.Cube.TkoLO

set_option autoImplicit false

namespace Cube
open Finset HZ
open scoped Classical

variable {F : Type} [Field F]

/-- **Littlewood-Offord.** Subset sums of k non-zero elements take one value at most C(k, k/2) times. -/
theorem offord (hF : BigChar F) {J : Type} [Fintype J] [DecidableEq J] (hk : Fintype.card J ≤ 64) (y : J → F)
    (hy : ∀ j, y j ≠ 0) (c : F) :
    #{ε : J → Bool | ∑ j, (if ε j then y j else 0) = c} ≤ (Fintype.card J).choose (Fintype.card J / 2) := by
  have e := Fintype.equivFin J
  have h := lo_fin hF (Fintype.card J) (y ∘ e.symm) (fun j => hy _) {c} (by rw [card_singleton]; omega)
  rw [card_singleton, loS_one, ← cnt_equiv e y {c}] at h
  simpa only [mem_singleton] using h

/-- The same for signs. -/
theorem offord_sign (hF : BigChar F) {J : Type} [Fintype J] [DecidableEq J] (hk : Fintype.card J ≤ 64) (y : J → F)
    (hy : ∀ j, y j ≠ 0) (c : F) :
    #{ε : J → Bool | ∑ j, sgn F (ε j) * y j = c} ≤ (Fintype.card J).choose (Fintype.card J / 2) := by
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast hF 2 (by norm_num) (by norm_num)
  have key := offord hF hk (fun j => 2 * y j) (fun j => mul_ne_zero h2 (hy j)) (∑ j, y j - c)
  refine le_trans (le_of_eq ?_) key
  congr 1
  ext ε
  simp only [mem_filter, mem_univ, true_and]
  have e : ∑ j, sgn F (ε j) * y j = ∑ j, y j - ∑ j, (if ε j then 2 * y j else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases ε j <;> simp [sgn] <;> ring
  rw [e]
  constructor <;> intro h <;> linear_combination -h

private theorem sep2 {u v : F} {bu bv : Bool} (hb : bu ≠ bv)
    (h1 : (if bu = true then u else 0) + (if bv = true then v else 0) = 0) (h0 : u + v = 0) : u = 0 ∧ v = 0 := by
  cases bu <;> cases bv <;> simp at hb h1
  · exact ⟨by linear_combination h0 - h1, h1⟩
  · exact ⟨h1, by linear_combination h0 - h1⟩

private theorem sep3 {u v w : F} {bu bv bw : Bool} (hb : bu ≠ bv)
    (h1 : (if bu = true then u else 0) + ((if bv = true then v else 0) + (if bw = true then w else 0)) = 0)
    (h0 : u + (v + w) = 0) : u = 0 ∨ v = 0 := by
  cases bu <;> cases bv <;> cases bw <;> simp at hb h1 <;>
    first
    | exact Or.inl (by linear_combination h1)
    | exact Or.inr (by linear_combination h1)
    | exact Or.inl (by linear_combination h0 - h1)
    | exact Or.inr (by linear_combination h0 - h1)

/-- At most three distinct vertices of a cube are independent. -/
theorem three {J : Type} {r : ℕ} (T : Finset J) (hT : #T ≤ 3) (l : J → Lab r) (hl : Set.InjOn l T) (y : J → F)
    (h : ∀ ρ : Row r, ∑ j ∈ T, (if inRow (l j) ρ = true then y j else 0) = 0) : ∀ j ∈ T, y j = 0 := by
  classical
  have hrow : ∀ q, ∑ j ∈ T, (if l j q = true then y j else 0) = 0 := fun q => by simpa [inRow] using! h (some q)
  have htot : ∑ j ∈ T, y j = 0 := by simpa [inRow] using h none
  have hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ q, l a q ≠ l b q := fun a ha b hb hab =>
    Function.ne_iff.1 fun e => hab (hl ha hb e)
  obtain h0 | h1 | h2 | h3 : #T = 0 ∨ #T = 1 ∨ #T = 2 ∨ #T = 3 := by omega
  · rw [card_eq_zero] at h0
    subst h0
    simp
  · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
    intro j hj
    rw [mem_singleton] at hj
    subst hj
    simpa using htot
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
    obtain ⟨q, hq⟩ := hsep a (by simp) b (by simp) hab
    have hr := hrow q
    rw [sum_pair hab] at hr htot
    have := sep2 hq hr htot
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact this.1
    · exact this.2
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
    obtain ⟨q1, hq1⟩ := hsep a (by simp) b (by simp) hab
    obtain ⟨q2, hq2⟩ := hsep a (by simp) c (by simp) hac
    obtain ⟨q3, hq3⟩ := hsep b (by simp) c (by simp) hbc
    have hr1 := hrow q1
    have hr2 := hrow q2
    have hr3 := hrow q3
    rw [sum_insert (by simp [hab, hac]), sum_pair hbc] at hr1 hr2 hr3 htot
    have e1 := sep3 (u := y a) (v := y b) (w := y c) (bu := l a q1) (bv := l b q1) (bw := l c q1) hq1
      (by linear_combination hr1) (by linear_combination htot)
    have e2 := sep3 (u := y a) (v := y c) (w := y b) (bu := l a q2) (bv := l c q2) (bw := l b q2) hq2
      (by linear_combination hr2) (by linear_combination htot)
    have e3 := sep3 (u := y b) (v := y c) (w := y a) (bu := l b q3) (bv := l c q3) (bw := l a q3) hq3
      (by linear_combination hr3) (by linear_combination htot)
    have hall : y a = 0 ∧ y b = 0 ∧ y c = 0 := by
      rcases e1 with h | h <;> rcases e2 with h' | h' <;> rcases e3 with h'' | h'' <;> refine ⟨?_, ?_, ?_⟩ <;>
        first
        | linear_combination h
        | linear_combination h'
        | linear_combination h''
        | linear_combination htot - h - h'
        | linear_combination htot - h - h''
        | linear_combination htot - h' - h''
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2

end Cube
