-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/Geo.lean: sixteen seeds, the least passing one: ε (1 + e + .. + e^15) + e^16, e the chance that a seed fails.
-/
import Theory.Cube2.Seeds

set_option autoImplicit false

namespace Cube2
open Finset HZ Cube Cube.Par
open scoped Classical

/-- Seeds before i fail, and seed i has Q. -/
theorem share_first {X : Type} [Fintype X] [Nonempty X] {n : ℕ} (i : Fin n) (N Q : X → Prop) :
    share (fun ω : Fin n → X => (∀ j < i, N (ω j)) ∧ Q (ω i)) = share N ^ (i : ℕ) * share Q := by
  have h := avg_pi n (fun (j : Fin n) (x : X) => (if j < i then (if N x then (1 : ℝ) else 0) else 1) * (if j = i then (if Q x then (1 : ℝ) else 0) else 1))
  have hL : (avg fun ω : Fin n → X => ∏ j, ((if j < i then (if N (ω j) then (1 : ℝ) else 0) else 1) *
      (if j = i then (if Q (ω j) then (1 : ℝ) else 0) else 1))) = share (fun ω : Fin n → X => (∀ j < i, N (ω j)) ∧ Q (ω i)) := by
    unfold share
    refine avg_congr fun ω => ?_
    rw [prod_mul_distrib, prod_ite_eq' univ i (fun j => if Q (ω j) then (1 : ℝ) else 0), if_pos (mem_univ i)]
    by_cases h1 : ∀ j < i, N (ω j)
    · rw [prod_eq_one fun j _ => by
        split_ifs with hj hN
        · rfl
        · exact absurd (h1 j hj) hN
        · rfl, one_mul]
      by_cases h2 : Q (ω i)
      · rw [if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_neg h2, if_neg fun h => h2 h.2]
    · have h1' := h1
      push Not at h1'
      obtain ⟨j, hj, hN⟩ := h1'
      rw [prod_eq_zero (mem_univ j) (by rw [if_pos hj, if_neg hN]), zero_mul]
      exact (if_neg fun h : (∀ j < i, N (ω j)) ∧ Q (ω i) => h1 h.1).symm
  have hR : ∏ j : Fin n, (avg fun x : X => (if j < i then (if N x then (1 : ℝ) else 0) else 1) *
      (if j = i then (if Q x then (1 : ℝ) else 0) else 1)) = share N ^ (i : ℕ) * share Q := by
    have e : ∀ j : Fin n, (avg fun x : X => (if j < i then (if N x then (1 : ℝ) else 0) else 1) *
        (if j = i then (if Q x then (1 : ℝ) else 0) else 1)) = (if j < i then share N else 1) * (if j = i then share Q else 1) := fun j => by
      rcases lt_trichotomy j i with hj | hj | hj
      · simp only [if_pos hj, if_neg hj.ne, mul_one]
        rfl
      · simp only [if_neg (not_lt.2 hj.ge), if_pos hj, one_mul]
        rfl
      · simp only [if_neg (not_lt.2 hj.le), if_neg hj.ne', mul_one]
        exact avg_const 1
    rw [prod_congr rfl fun j _ => e j, prod_mul_distrib, prod_ite_eq' univ i (fun _ => share Q), if_pos (mem_univ i),
      prod_ite, prod_const, prod_const_one, mul_one]
    congr 2
    have : (univ.filter fun j : Fin n => j < i) = Iio i := by ext; simp
    rw [this, Fin.card_Iio]
  rw [← hL, ← hR]
  exact h

/-- The least passing seed. -/
theorem seeds_geo {X : Type} [Fintype X] [Nonempty X] {n : ℕ} (Pa E : X → Prop) (pick : (Fin n → X) → Fin n)
    (hpick : ∀ ω, (∃ i, Pa (ω i)) → Pa (ω (pick ω)) ∧ ∀ j < pick ω, ¬ Pa (ω j)) {b e : ℝ} (hb : share (fun z => Pa z ∧ E z) ≤ b)
    (he : share (fun z => ¬ Pa z) ≤ e) :
    share (fun ω : Fin n → X => E (ω (pick ω))) ≤ b * ∑ i ∈ range n, e ^ i + e ^ n := by
  have hN0 := share_nonneg fun z : X => ¬ Pa z
  have hb0 := share_nonneg fun z : X => Pa z ∧ E z
  have h1 : share (fun ω : Fin n → X => E (ω (pick ω))) ≤ share (fun ω : Fin n → X =>
      (∃ i ∈ (univ : Finset (Fin n)), (∀ j < i, ¬ Pa (ω j)) ∧ (Pa (ω i) ∧ E (ω i))) ∨ ∀ i, ¬ Pa (ω i)) := share_mono fun ω hω => by
    by_cases hp : ∃ i, Pa (ω i)
    · exact Or.inl ⟨pick ω, mem_univ _, (hpick ω hp).2, (hpick ω hp).1, hω⟩
    · exact Or.inr (not_exists.1 hp)
  refine h1.trans ((share_or_le _ _).trans (add_le_add ?_ ?_))
  · refine (share_exists univ (fun i (ω : Fin n → X) => (∀ j < i, ¬ Pa (ω j)) ∧ (Pa (ω i) ∧ E (ω i)))).trans ?_
    rw [sum_congr rfl fun i _ => share_first i (fun z => ¬ Pa z) (fun z => Pa z ∧ E z), mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => b * e ^ i) n]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul hb (pow_le_pow_left₀ hN0 he _) (pow_nonneg hN0 _) (hb0.trans hb)
  · rw [share_all fun z : X => ¬ Pa z]
    exact pow_le_pow_left₀ hN0 he n

end Cube2
