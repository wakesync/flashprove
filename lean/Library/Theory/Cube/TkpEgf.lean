-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/TkpEgf.lean: the proof of egf in Moment.lean. The maps from s places to M cubes with given fibre sizes κ number at
most s! / ∏ κ_b!, so the sum over all maps is at most s! times the coefficient of y^s in the M-th power of the cube's series.
-/
import Theory.Cube.Defs

set_option autoImplicit false

namespace Cube.Tkp
open Finset
open scoped Classical

/-- The fibre size of b under β. -/
def fib {s M : ℕ} (β : Fin s → Fin M) (b : Fin M) : ℕ := #{j | β j = b}

theorem fib_cons {s M : ℕ} (c : Fin M) (β : Fin s → Fin M) (b : Fin M) :
    fib (Fin.cons c β : Fin (s + 1) → Fin M) b = fib β b + if c = b then 1 else 0 := by
  unfold fib
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]

theorem sum_fib {s M : ℕ} (β : Fin s → Fin M) : ∑ b, fib β b = s := by
  unfold fib
  rw [← card_eq_sum_card_fiberwise (f := β) (s := univ) (t := univ) (fun j _ => mem_univ (β j))]
  simp

/-- The number of maps with fibre sizes κ. -/
noncomputable def cnt (s : ℕ) {M : ℕ} (κ : Fin M → ℕ) : ℕ := #{β : Fin s → Fin M | (fun b => fib β b) = κ}

theorem cnt_zero_of {s M : ℕ} {κ : Fin M → ℕ} (h : ∑ b, κ b ≠ s) : cnt s κ = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro β _ hβ
  apply h
  rw [← sum_fib β]
  exact sum_congr rfl fun b _ => (congrFun hβ b).symm

theorem cnt_succ (s : ℕ) {M : ℕ} (κ : Fin M → ℕ) :
    cnt (s + 1) κ = ∑ c : Fin M, #{β : Fin s → Fin M | (fun b => fib (Fin.cons c β : Fin (s + 1) → Fin M) b) = κ} := by
  unfold cnt
  have := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (s + 1) => Fin M)
    (fun z : Fin M × (Fin s → Fin M) =>
      if (fun b => fib (Fin.cons z.1 z.2 : Fin (s + 1) → Fin M) b) = κ then (1 : ℕ) else 0)
    (fun β : Fin (s + 1) → Fin M => if (fun b => fib β b) = κ then (1 : ℕ) else 0) (fun z => rfl)
  rw [card_filter, ← this, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [card_filter]

theorem cnt_mul_le (s : ℕ) {M : ℕ} (κ : Fin M → ℕ) : cnt s κ * ∏ b, Nat.factorial (κ b) ≤ Nat.factorial s := by
  induction s generalizing κ with
  | zero =>
    by_cases hs : ∑ b, κ b = 0
    · have hk : ∀ b, κ b = 0 := fun b => (sum_eq_zero_iff.1 hs) b (mem_univ b)
      have h1 : cnt 0 κ ≤ 1 := by
        unfold cnt
        calc _ ≤ #(univ : Finset (Fin 0 → Fin M)) := card_le_univ _
          _ = 1 := by simp
      simp only [hk, Nat.factorial_zero, prod_const_one, mul_one]
      exact h1
    · rw [cnt_zero_of hs, zero_mul]
      exact Nat.zero_le _
  | succ s ih =>
    by_cases hs : ∑ b, κ b = s + 1
    swap
    · rw [cnt_zero_of hs, zero_mul]
      exact Nat.zero_le _
    have hc : ∀ c : Fin M,
        #{β : Fin s → Fin M | (fun b => fib (Fin.cons c β : Fin (s + 1) → Fin M) b) = κ} * ∏ b, Nat.factorial (κ b) ≤
          κ c * Nat.factorial s := by
      intro c
      rcases Nat.eq_zero_or_pos (κ c) with h0 | hpos
      · have : #{β : Fin s → Fin M | (fun b => fib (Fin.cons c β : Fin (s + 1) → Fin M) b) = κ} = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro β _ hβ
          have h := congrFun hβ c
          have h' : fib (Fin.cons c β : Fin (s + 1) → Fin M) c = κ c := h
          rw [fib_cons, if_pos (rfl : c = c), h0] at h'
          omega
        rw [this, zero_mul]
        exact Nat.zero_le _
      · let κ' : Fin M → ℕ := Function.update κ c (κ c - 1)
        have hin : #{β : Fin s → Fin M | (fun b => fib (Fin.cons c β : Fin (s + 1) → Fin M) b) = κ} = cnt s κ' := by
          unfold cnt
          congr 1
          refine filter_congr fun β _ => ?_
          rw [funext_iff, funext_iff]
          refine forall_congr' fun b => ?_
          show fib (Fin.cons c β : Fin (s + 1) → Fin M) b = κ b ↔ fib β b = κ' b
          rw [fib_cons]
          by_cases hb : b = c
          · subst hb
            simp only [κ', Function.update_apply, if_true]
            omega
          · have hcb : c ≠ b := Ne.symm hb
            simp only [κ', Function.update_apply, if_neg hb, if_neg hcb, add_zero]
        have hkc : κ' c = κ c - 1 := by simp [κ']
        have hprod : ∏ b, Nat.factorial (κ b) = κ c * ∏ b, Nat.factorial (κ' b) := by
          rw [← mul_prod_erase univ (fun b => Nat.factorial (κ b)) (mem_univ c),
            ← mul_prod_erase univ (fun b => Nat.factorial (κ' b)) (mem_univ c)]
          have e1 : ∏ b ∈ univ.erase c, Nat.factorial (κ' b) = ∏ b ∈ univ.erase c, Nat.factorial (κ b) :=
            prod_congr rfl fun b hb => by
              have : b ≠ c := ne_of_mem_erase hb
              simp [κ', Function.update_apply, this]
          rw [e1, hkc, ← mul_assoc, Nat.mul_factorial_pred hpos.ne']
        rw [hin, hprod]
        calc cnt s κ' * (κ c * ∏ b, Nat.factorial (κ' b)) = κ c * (cnt s κ' * ∏ b, Nat.factorial (κ' b)) := by ring
          _ ≤ κ c * Nat.factorial s := Nat.mul_le_mul_left _ (ih κ')
    rw [cnt_succ, sum_mul]
    calc _ ≤ ∑ c : Fin M, κ c * Nat.factorial s := sum_le_sum fun c _ => hc c
      _ = Nat.factorial (s + 1) := by rw [← sum_mul, hs, Nat.factorial_succ]

/-- **The exponential series.** -/
theorem egf' {M s : ℕ} (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) {y : ℝ} (hy : 0 ≤ y) :
    (∑ β : Fin s → Fin M, ∏ b, w #{j | β j = b}) * y ^ s ≤
      s.factorial * (∑ k ∈ range (s + 1), w k * y ^ k / k.factorial) ^ M := by
  have hmaps : ∀ β ∈ (univ : Finset (Fin s → Fin M)),
      (fun b => fib β b) ∈ Fintype.piFinset fun _ : Fin M => range (s + 1) :=
    fun β _ => Fintype.mem_piFinset.2 fun b => mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans (by simp)))
  have hL : (∑ β : Fin s → Fin M, ∏ b, w #{j | β j = b}) =
      ∑ κ ∈ Fintype.piFinset (fun _ : Fin M => range (s + 1)), (cnt s κ : ℝ) * ∏ b, w (κ b) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun κ _ => ?_
    have hin : ∀ β ∈ ({β ∈ (univ : Finset (Fin s → Fin M)) | (fun b => fib β b) = κ}),
        ∏ b, w #{j | β j = b} = ∏ b, w (κ b) := fun β hβ => prod_congr rfl fun b _ => by
      have h := congrFun (mem_filter.1 hβ).2 b
      rw [← h]
      rfl
    rw [sum_congr rfl hin, sum_const, nsmul_eq_mul]
    rfl
  have hR : (∑ k ∈ range (s + 1), w k * y ^ k / k.factorial) ^ M =
      ∑ κ ∈ Fintype.piFinset (fun _ : Fin M => range (s + 1)), ∏ b, (w (κ b) * y ^ κ b / (κ b).factorial) := by
    rw [← Fin.prod_const M (∑ k ∈ range (s + 1), w k * y ^ k / k.factorial), prod_univ_sum]
  rw [hL, hR, sum_mul, mul_sum]
  refine sum_le_sum fun κ _ => ?_
  have hX : 0 ≤ (∏ b, w (κ b)) * ∏ b, y ^ κ b :=
    mul_nonneg (prod_nonneg fun b _ => hw _) (prod_nonneg fun b _ => pow_nonneg hy _)
  have hF : (0 : ℝ) < ∏ b, ((κ b).factorial : ℝ) := prod_pos fun b _ => by positivity
  have hprod : ∏ b, (w (κ b) * y ^ κ b / (κ b).factorial) =
      (∏ b, w (κ b)) * (∏ b, y ^ κ b) / ∏ b, ((κ b).factorial : ℝ) := by
    rw [prod_div_distrib, prod_mul_distrib]
  rw [hprod]
  by_cases hs : ∑ b, κ b = s
  · have hy' : y ^ s = ∏ b, y ^ κ b := by rw [prod_pow_eq_pow_sum, hs]
    have hc : (cnt s κ : ℝ) * ∏ b, ((κ b).factorial : ℝ) ≤ s.factorial := by exact_mod_cast cnt_mul_le s κ
    rw [hy']
    calc (cnt s κ : ℝ) * (∏ b, w (κ b)) * ∏ b, y ^ κ b =
        ((cnt s κ : ℝ) * ∏ b, ((κ b).factorial : ℝ)) *
          ((∏ b, w (κ b)) * (∏ b, y ^ κ b) / ∏ b, ((κ b).factorial : ℝ)) := by
          field_simp <;> ring
      _ ≤ (s.factorial : ℝ) * ((∏ b, w (κ b)) * (∏ b, y ^ κ b) / ∏ b, ((κ b).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hc (div_nonneg hX hF.le)
  · rw [cnt_zero_of hs]
    simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (div_nonneg hX hF.le)

end Cube.Tkp
