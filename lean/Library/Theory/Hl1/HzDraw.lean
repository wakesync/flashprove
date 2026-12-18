-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HzDraw.lean: DRAWS IN GROUPS.

COUNTS, no chances. HZ.groups_miss: Z a set of places fixed before the draw; one place in each group, read off a raw word of M values, each
place of the group by at least lo of them: (draws that miss Z) * M^|Z| <= (M - lo)^|Z| * (all draws).
LIMITS. That a draw by rejection or from an oracle's stream is uniform is not said here.
-/
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

set_option autoImplicit false

namespace HZ
open Finset
open scoped Classical

/-! ## (a) One place a group -/

theorem bern (M lo z : ℕ) (h : lo ≤ M) : (M - lo * z) * M ^ z ≤ (M - lo) ^ z * M := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hs : (M - lo * (z + 1)) * M ≤ (M - lo * z) * (M - lo) := by
      by_cases hc : lo * (z + 1) ≤ M
      · have hz : lo * z ≤ M := (Nat.mul_le_mul_left lo z.le_succ).trans hc
        zify [hc, hz, h]
        nlinarith [mul_nonneg (Int.natCast_nonneg lo) (mul_nonneg (Int.natCast_nonneg lo) (Int.natCast_nonneg z))]
      · rw [Nat.sub_eq_zero_of_le (by omega)]
        simp
    calc (M - lo * (z + 1)) * M ^ (z + 1) = ((M - lo * (z + 1)) * M) * M ^ z := by ring
      _ ≤ ((M - lo * z) * (M - lo)) * M ^ z := Nat.mul_le_mul_right _ hs
      _ = ((M - lo * z) * M ^ z) * (M - lo) := by ring
      _ ≤ ((M - lo) ^ z * M) * (M - lo) := Nat.mul_le_mul_right _ ih
      _ = (M - lo) ^ (z + 1) * M := by ring

theorem groups_miss {ι Γ W : Type*} [Fintype ι] [Fintype Γ] [Fintype W] (γ : ι → Γ) (pick : Γ → W → ι) (lo : ℕ)
    (hlo : ∀ j, lo ≤ #{w | pick (γ j) w = j}) (Z : Finset ι) :
    Nat.card {ω : Γ → W // ∀ g, pick g (ω g) ∉ Z} * Fintype.card W ^ #Z ≤ (Fintype.card W - lo) ^ #Z * Fintype.card (Γ → W) := by
  obtain ⟨z, hz⟩ : ∃ z : Γ → ℕ, z = fun g => #{j ∈ Z | γ j = g} := ⟨_, rfl⟩
  have hsum : #Z = ∑ g, z g := by
    rw [hz]
    exact card_eq_sum_card_fiberwise (f := γ) (t := univ) fun j _ => mem_univ _
  have hcard : Nat.card {ω : Γ → W // ∀ g, pick g (ω g) ∉ Z} = ∏ g, #{w | pick g w ∉ Z} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Fintype.card_piFinset]
    congr 1
    ext ω
    simp
  by_cases hle : lo ≤ Fintype.card W
  swap
  · -- lo over the number of words: no places at all
    have hZ : Z = ∅ := by
      refine eq_empty_of_forall_notMem fun j _ => hle ((hlo j).trans ?_)
      exact card_le_univ _
    subst hZ
    simp only [card_empty, pow_zero, mul_one, one_mul]
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have hone : ∀ g, #{w | pick g w ∉ Z} ≤ Fintype.card W - lo * z g := fun g => by
    have h1 : #{w | pick g w ∈ Z} + #{w | ¬ pick g w ∈ Z} = Fintype.card W := by
      rw [card_filter_add_card_filter_not]
      rfl
    have h2 : lo * z g ≤ #{w | pick g w ∈ Z} := by
      have h3 : ∑ j ∈ Z with γ j = g, #{w | pick g w = j} ≤ #{w | pick g w ∈ Z} := by
        rw [← card_biUnion]
        · refine card_le_card fun w hw => ?_
          simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hw ⊢
          obtain ⟨j, hj, hwj⟩ := hw
          rw [hwj]
          exact hj.1
        · intro i _ j _ hij
          refine disjoint_left.2 fun w hw hw' => hij ?_
          simp only [mem_filter, mem_univ, true_and] at hw hw'
          exact hw.symm.trans hw'
      refine le_trans ?_ h3
      rw [hz, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun j hj => ?_
      have := hlo j
      rwa [(mem_filter.1 hj).2] at this
    omega
  rw [hcard, hsum, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, Fintype.card_fun, ← card_univ (α := Γ), ← prod_const, ← prod_mul_distrib,
    ← prod_mul_distrib]
  exact prod_le_prod' fun g _ => (Nat.mul_le_mul_right _ (hone g)).trans (bern _ _ _ hle)

end HZ
