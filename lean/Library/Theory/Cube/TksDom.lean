-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/TksDom.lean: how far a map moves the uniform law (Dom), and helpers for the draw of a seed:
the three sorts (HzSort.sort_law) each pay exp(n^2 / 2^128).
Dom.of_law holds for any finite target.
-/
import Theory.Cube.TksEq

set_option autoImplicit false

namespace Cube
open Finset HZ
open scoped Classical

/-- f moves the uniform law by at most the factor C: the mean of g ∘ f is at most C times the mean of g, for g ≥ 0. -/
def Dom {α β : Type*} [Fintype α] [Fintype β] (C : ℝ) (f : α → β) : Prop :=
  ∀ g : β → ℝ, (∀ b, 0 ≤ g b) → (avg fun a => g (f a)) ≤ C * avg g

section
variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem Dom.equiv (e : α ≃ β) : Dom 1 e := fun g _ => by rw [avg_equiv, one_mul]

theorem Dom.congr {C : ℝ} {f f' : α → β} (h : ∀ a, f a = f' a) (hf : Dom C f') : Dom C f := fun g hg => by
  rw [show (fun a => g (f a)) = fun a => g (f' a) from funext fun a => by rw [h]]
  exact hf g hg

theorem Dom.comp {C D : ℝ} {f : α → β} {h : β → γ} (hf : Dom C f) (hh : Dom D h) (hC : 0 ≤ C) :
    Dom (C * D) (fun a => h (f a)) := fun g hg =>
  (hf (fun b => g (h b)) fun b => hg _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hh g hg) hC)

theorem Dom.prodMap {C D : ℝ} {f : α → β} {h : γ → δ} (hf : Dom C f) (hh : Dom D h) (hD : 0 ≤ D) :
    Dom (C * D) (Prod.map f h) := fun g hg => by
  rw [avg_prod, avg_prod g]
  calc (avg fun a => avg fun c => g (Prod.map f h (a, c))) ≤ avg fun a => D * avg fun d => g (f a, d) :=
        avg_mono fun a => hh (fun d => g (f a, d)) fun d => hg _
    _ = D * avg fun a => avg fun d => g (f a, d) := (avg_mul_left _ _).symm
    _ ≤ D * (C * avg fun b => avg fun d => g (b, d)) :=
        mul_le_mul_of_nonneg_left (hf (fun b => avg fun d => g (b, d)) fun b => avg_nonneg fun d => hg _) hD
    _ = C * D * avg fun b => avg fun d => g (b, d) := by ring

theorem Dom.mono {C C' : ℝ} {f : α → β} (hf : Dom C f) (h : C ≤ C') : Dom C' f := fun g hg =>
  (hf g hg).trans (mul_le_mul_of_nonneg_right h (avg_nonneg hg))

theorem Dom.share_le {C : ℝ} {f : α → β} (hf : Dom C f) (E : β → Prop) : HZ.share (fun a => E (f a)) ≤ C * HZ.share E := by
  unfold HZ.share
  exact hf (fun b => if E b then 1 else 0) fun b => by
    show 0 ≤ (if E b then (1 : ℝ) else 0)
    split_ifs <;> norm_num

/-- From shares to means, for any finite target. -/
theorem Dom.of_law (part : α → β) (C : ℝ) (hlaw : ∀ e, HZ.share (fun ξ => part ξ = e) * Fintype.card β ≤ C) : Dom C part := by
  intro f hf
  have h1 : (avg fun ξ => f (part ξ)) = ∑ e, f e * HZ.share fun ξ => part ξ = e := by
    have h2 : ∀ e, f e * (HZ.share fun ξ => part ξ = e) = avg fun ξ => if part ξ = e then f e else 0 := fun e => by
      unfold HZ.share
      rw [avg_mul_left]
      exact avg_congr fun ξ => by split_ifs <;> simp
    rw [sum_congr rfl fun e _ => h2 e, ← avg_sum]
    refine avg_congr fun ξ => ?_
    rw [sum_ite_eq univ (part ξ) f, if_pos (mem_univ _)]
  rw [h1]
  by_cases h0 : Fintype.card β = 0
  · haveI : IsEmpty β := Fintype.card_eq_zero_iff.1 h0
    simp [avg]
  have hn : (0 : ℝ) < Fintype.card β := by exact_mod_cast Nat.pos_of_ne_zero h0
  unfold avg
  rw [mul_div_assoc', mul_sum, le_div_iff₀ hn, sum_mul]
  refine sum_le_sum fun e _ => ?_
  have := mul_le_mul_of_nonneg_left (hlaw e) (hf e)
  nlinarith

end

/-- The sort of n keys below M, as a permutation (the rank of each place). -/
theorem Dom.sort (n M : ℕ) (hM : 0 < M) :
    Dom (Real.exp ((n : ℝ) ^ 2 / (2 * M))) (fun k : Fin n → Fin M => (Tuple.sort k).symm) :=
  Dom.of_law _ _ fun σ => by
    rw [Fintype.card_perm, Fintype.card_fin]
    refine le_trans (le_of_eq ?_) (sort_law n M hM σ.symm)
    congr 1
    unfold HZ.share
    refine avg_congr fun k => ?_
    have hiff : (Tuple.sort k).symm = σ ↔ Tuple.sort k = σ.symm :=
      ⟨fun h => by rw [← h, Equiv.symm_symm], fun h => by rw [h, Equiv.symm_symm]⟩
    beta_reduce
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (hiff.1 h1) h2 | exact absurd (hiff.2 h2) h1

/-! ## Items -/

/-- An item is its key and its low bit. -/
def itemSplit (t : ℕ) : Fin (2 ^ (t + 1)) ≃ Fin (2 ^ t) × Bool where
  toFun i := (keyOf t i, bitOf t i)
  invFun x := ⟨2 * x.1.val + x.2.toNat, by
    have h1 := x.1.2
    have h2 : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t
    have h3 := Bool.toNat_le x.2
    omega⟩
  left_inv i := Fin.ext (by
    show 2 * (i.val / 2) + (decide (i.val % 2 = 1)).toNat = i.val
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h] <;> omega)
  right_inv x := by
    obtain ⟨k, b⟩ := x
    refine Prod.ext (Fin.ext ?_) ?_
    · show (2 * k.val + b.toNat) / 2 = k.val
      cases b <;> simp <;> omega
    · show decide ((2 * k.val + b.toNat) % 2 = 1) = b
      cases b <;> simp <;> omega

/-! ## The draw of a seed -/

namespace Par

theorem exp_small {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + 2 * |x| := by
  have := Real.abs_exp_sub_one_le hx
  have h2 := le_abs_self (Real.exp x - 1)
  linarith

end Par

end Cube
