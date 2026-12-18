-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldCount.lean: the four counts under a single fold: a line, triples, coins of the same toss, earlier tosses. -/
import KL.CodesKit
import KL.FoldMath
namespace KL.Single
open Finset Function
open scoped NNRat
variable {F V W Y : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup Y] [Module F Y]

open Classical in
/-- **Lemma 1.** A pair that is off at more than a places has few points on its line that are off at b places at most. -/
theorem line_holds {n a b : ℕ} (d₀ d₁ : ℕ → W) (far : ∀ B : Finset ℕ, #B ≤ a → ¬ ∀ i < n, i ∉ B → d₀ i = 0 ∧ d₁ i = 0) (A : Finset F) (lt : b ≤ a)
    (near : ∀ x ∈ A, ∃ B : Finset ℕ, #B ≤ b ∧ ∀ i < n, i ∉ B → d₀ i + x • d₁ i = 0) : #A ≤ (a + 1) / (a + 1 - b) := by
  obtain ⟨D, sub, size⟩ := exists_subset_card_eq (s := {i ∈ range n | ¬ (d₀ i = 0 ∧ d₁ i = 0)}) (n := a + 1)
    (not_le.1 fun few => far _ few fun i hi out => by_contra fun no => out (mem_filter.2 ⟨mem_range.2 hi, no⟩))
  rw [Nat.le_div_iff_mul_le (by omega)]
  refine (card_mul_le_card_mul (fun x i => d₀ i + x • d₁ i = 0) (t := D) (n := 1) (fun x hx => ?_) fun i hi => card_le_one.2 fun x hx y hy => ?_).trans_eq (by rw [size, mul_one])
  · obtain ⟨B, few, agree⟩ := near x hx
    refine le_trans (by omega) ((le_card_sdiff B D).trans (card_le_card fun i hi => ?_))
    exact mem_filter.2 ⟨(mem_sdiff.1 hi).1, agree i (mem_range.1 (mem_filter.1 (sub (mem_sdiff.1 hi).1)).1) (mem_sdiff.1 hi).2⟩
  · have hx := (mem_filter.1 hx).2
    have hy := (mem_filter.1 hy).2
    refine by_contra fun ne => (mem_filter.1 (sub hi)).2 ?_
    have one : d₁ i = 0 := (smul_eq_zero.1 (by rw [sub_smul, sub_eq_zero]; exact add_left_cancel (hx.trans hy.symm))).resolve_left (sub_ne_zero.2 ne)
    exact ⟨by simpa [one] using hx, one⟩

/-- It is 0 if the three points lie on a line. -/
def defect (t : (F × V) × (F × V) × F × V) : V := (t.2.2.1 - t.1.1) • (t.2.1.2 - t.1.2) - (t.2.1.1 - t.1.1) • (t.2.2.2 - t.1.2)
/-- Points c x of a set P that fit a line of answers, at most T of them on a line that fits it. -/
def Fitting (P : Finset (F × V)) (φ : V →ₗ[F] Y) (T : ℕ) (A : Finset F) : Prop := ∃ (c : F → V) (y₀ y₁ : Y), (∀ x ∈ A, (x, c x) ∈ P ∧ φ (c x) = y₀ + x • y₁) ∧
  ∀ c₀ c₁, φ c₀ = y₀ → φ c₁ = y₁ → ∀ A' ⊆ A, (∀ x ∈ A', c x = c₀ + x • c₁) → #A' ≤ T
open Classical in
/-- **Lemma 2.** -/
theorem triples_le {P : Finset (F × V)} {φ : V →ₗ[F] Y} {T : ℕ} {A : Finset F} (h : Fitting P φ T A) :
    triples T #A ≤ #{t ∈ P ×ˢ P ×ˢ P | defect t ≠ 0 ∧ φ (defect t) = 0} := by
  obtain ⟨c, y₀, y₁, fit, line⟩ := h
  let at' (q : (_ : F × F) × F) := ((q.1.1, c q.1.1), (q.1.2, c q.1.2), q.2, c q.2)
  refine le_trans ?_ (card_le_card_of_injOn at' (s := A.offDiag.sigma fun q => {x ∈ A | defect (at' ⟨q, x⟩) ≠ 0}) (fun q hq => ?_) fun q _ q' _ e => ?_)
  · rw [card_sigma, triples, Nat.mul_sub_one, ← offDiag_card]
    refine card_nsmul_le_sum _ _ _ fun ⟨u, v⟩ hq => ?_
    obtain ⟨hu, hv, ne⟩ := mem_offDiag.1 hq
    have ne : v - u ≠ 0 := sub_ne_zero.2 ne.symm
    have one : φ ((v - u)⁻¹ • (c v - c u)) = y₁ := by
      rw [map_smul, map_sub, (fit u hu).2, (fit v hv).2, add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ ne]
    have := line (c u - u • (v - u)⁻¹ • (c v - c u)) _ (by rw [map_sub, map_smul, one, (fit u hu).2, add_sub_cancel_right]) one
      {x ∈ A | ¬ defect (at' ⟨(u, v), x⟩) ≠ 0} (filter_subset _ _) fun x hx => by
        have e := congrArg ((v - u)⁻¹ • ·) (sub_eq_zero.1 (not_not.1 (mem_filter.1 hx).2))
        simp only [at', inv_smul_smul₀ ne] at e
        rw [smul_comm] at e
        rw [sub_add, ← sub_smul, ← neg_sub x u, neg_smul, e]; abel
    have := card_filter_add_card_filter_not (s := A) fun x => defect (at' ⟨(u, v), x⟩) ≠ 0
    omega
  · obtain ⟨a, b⟩ := mem_sigma.1 (mem_coe.1 hq)
    obtain ⟨hu, hv, -⟩ := mem_offDiag.1 a
    obtain ⟨hx, ne⟩ := mem_filter.1 b
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨(fit _ hu).1, mem_product.2 ⟨(fit _ hv).1, (fit _ hx).1⟩⟩, ne, ?_⟩)
    simp only [defect, at', map_sub, map_smul, (fit _ hu).2, (fit _ hv).2, (fit _ hx).2]; module
  · obtain ⟨⟨_, _⟩, _⟩ := q
    obtain ⟨⟨_, _⟩, _⟩ := q'
    simp only [at', Prod.mk.injEq] at e
    obtain ⟨⟨rfl, -⟩, ⟨rfl, -⟩, rfl, -⟩ := e; rfl

/-- The count of triples lies over its tangent. -/
theorem tangent {T τ : ℕ} (h : T < τ) : ∃ d : ℕ, ∀ s, triples T τ + d * s ≤ triples T s + d * τ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  refine ⟨(T + k) * (k + 1) + (T + k + 1) * (k + 1) + (T + k + 1) * (T + k), fun s => ?_⟩
  have low : (s : ℤ) * (s - 1) * (s - T) ≤ triples T s := by
    rcases s with _ | s
    · simp
    · rw [triples, Nat.add_sub_cancel]; push_cast; rw [add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  rw [triples, Nat.add_sub_cancel, show T + k + 1 - T = k + 1 by omega]
  zify
  have : (0 : ℤ) ≤ (s - (T + k + 1)) ^ 2 * (s + T + 2 * k + 1) := by positivity
  linarith

/-- Markov's bound. -/
theorem markov {Z : Type} [Fintype Z] (X : Z → ℕ) (S : Finset Z) {g : ℕ} (h : ∀ z ∈ S, g ≤ X z) : #S * g ≤ ∑ z, X z :=
  (card_nsmul_le_sum _ _ _ h).trans (sum_le_sum_of_subset (subset_univ _))

open Classical in
/-- **Lemma 3.** But for few points z, fitting sets have at most τ members in the mean over the other coins. -/
theorem mean_le {Z R : Type} [Fintype Z] (all : Finset R) (φ : Z → V →ₗ[F] Y) {N most T τ : ℕ} (rare : ∀ d ≠ 0, #{z | φ z d = 0} ≤ N) (P : R → Finset (F × V))
    (few : ∀ ρ, #(P ρ) ≤ most) (h : T < τ) : ∃ S : Finset Z, #S * triples T τ ≤ most ^ 3 * N ∧
      ∀ z ∉ S, ∀ A : R → Finset F, (∀ ρ ∈ all, Fitting (P ρ) (φ z) T (A ρ)) → ∑ ρ ∈ all, #(A ρ) ≤ τ * #all := by
  rcases all.eq_empty_or_nonempty with rfl | some
  · exact ⟨∅, by simp, by simp⟩
  let X (z : Z) := ∑ ρ ∈ all, #{t ∈ P ρ ×ˢ P ρ ×ˢ P ρ | defect t ≠ 0 ∧ φ z (defect t) = 0}
  refine ⟨univ.filter fun z => triples T τ * #all ≤ X z, Nat.le_of_mul_le_mul_right ?_ some.card_pos, fun z out A fit => not_lt.1 fun many => out (mem_filter.2 ⟨mem_univ _, ?_⟩)⟩
  · rw [mul_assoc]
    refine (markov X _ fun z hz => (mem_filter.1 hz).2).trans ?_
    rw [sum_comm, mul_comm]
    refine sum_le_card_nsmul _ _ _ fun ρ _ => ?_
    simp only [card_filter]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ N fun t _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · by_cases e : defect t = 0
      · simp [e]
      · simpa only [e, ne_eq, not_false_eq_true, true_and, ← card_filter] using rare _ e
    · rw [card_product, card_product, pow_three]; gcongr <;> exact few ρ
  · obtain ⟨d, hd⟩ := tangent h
    have := sum_le_sum fun ρ hρ => (hd #(A ρ)).trans (Nat.add_le_add_right (triples_le (fit ρ hρ)) _)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at this
    have := Nat.mul_le_mul_left d many.le
    simp only [X]; nlinarith

open Classical in
/-- **Lemma 4.** Few points z leave more than a share 1 / g of the coins unlucky. -/
theorem later_le {Z R : Type} [Fintype Z] (all : Finset R) (bad : R → Z → Prop) {β : ℚ≥0} (h : ∀ ρ ∈ all, #{z | bad ρ z} ≤ β) (g : ℕ) :
    #{z | ¬ g * #{ρ ∈ all | bad ρ z} ≤ #all} ≤ g * β := by
  rcases all.eq_empty_or_nonempty with rfl | some
  · simp
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 some.card_pos)
  rw [← Nat.cast_mul]
  refine (Nat.cast_le.2 (markov (fun z => g * #{ρ ∈ all | bad ρ z}) _ fun z hz => (not_le.1 (mem_filter.1 hz).2).le)).trans ?_
  rw [← mul_sum, Nat.cast_mul, mul_assoc, mul_comm β, ← nsmul_eq_mul #all]
  simp only [card_filter] at h ⊢
  rw [sum_comm, Nat.cast_sum]
  exact mul_le_mul_right (sum_le_card_nsmul _ _ _ h) _
end KL.Single
