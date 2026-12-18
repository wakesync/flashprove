-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16FillCarry.lean: honest carries. -/
import KL.Bf16Long
import KL.ModelFill
namespace KL.Bf16
open Finset Function Spec Ends Nemotron
open Model (Here)
variable {X : Whole} {W : World} {e : Env} {c s t n : ℕ} {A : ℕ → ℤ}
/-- The sum up to word k, in units of that word. -/
def carried (A : ℕ → ℤ) (k : ℕ) : ℤ := (∑ j ∈ range (k + 1), 2 ^ (32 * j) * A j) / 2 ^ (32 * k)
theorem carried_succ (k) : carried A (k + 1) = carried A k / 2 ^ 32 + A (k + 1) := by
  rw [carried, sum_range_succ, Int.add_mul_ediv_left _ _ (two_pow_pos _).ne', mul_add, pow_add, ← Int.ediv_ediv_of_nonneg (two_pow_pos _).le]; rfl
theorem carried_le (h : ∀ k ≤ n, |A k| ≤ 2 ^ 95) : ∀ k ≤ n, -2 ^ 96 ≤ carried A k ∧ carried A k ≤ 2 ^ 96
  | 0, m => by have := abs_le.1 (h 0 m); simp [carried]; omega
  | k + 1, m => by have := abs_le.1 (h _ m); have := carried_le h k (by omega); rw [carried_succ]; omega
theorem carries_of {key total a} (h : Here X.ends c s t e) (hA : ∀ k ≤ n, |A k| ≤ 2 ^ 95) (ha : a.val W e = A (e (word (n + 1))))
    (T : ∀ k, Model.planes W (Model.cell total) [c, s, t, k] = bit (carried A k + 2 ^ 99)) (K : Model.planes W (Model.cell key) [c, s, t] = bit (carried A n + 2 ^ 100)) :
    (X.carries total (n + 1) a).At W e ∧ (X.signed key total (n + 1)).At W e := by
  have l := carried_le hA; have o : e (word (n + 1)) ≤ n := h.ok _; have := l _ o; have := l n le_rfl
  have f (k) (m : k ≤ n) : spell (bit (carried A k + 2 ^ 99)) 0 100 = _ := Model.spell_fit (by have := l k m; omega)
  refine ⟨Model.lay_fit (by simpa only [Model.bits_eq, vals_cons, vals_nil, Ix.val_one, h.card, h.slot, h.row] using T _) ?_ (by omega),
    Model.lay_fit (by simpa only [Model.bits_eq, vals_cons, vals_nil, Ix.val_one, h.card, h.slot, h.row] using K) ?_ (by omega)⟩ <;>
    simp only [Ex.val_add, Ex.val_sub, Ex.val_mul, Ex.val_num, Ex.val_upTo, Ex.val_tie, val_var, val_num, Cell.val_number, Model.bits_eq, vals_cons, vals_nil, Ix.val_one, Ix.val_num, h.card, h.slot, h.row, T, ha,
      Nat.add_sub_cancel, f n le_rfl, add_sub_cancel_right]
  generalize e (word (n + 1)) = k at *
  cases k with
  | zero => simp [carried, add_comm]
  | succ k =>
    have := Model.spell_high (f := 0) (k := 32) (n := 68) (bit_bits _) (f k (by omega))
    rw [sum_eq_single_of_mem k (mem_range.2 o) fun j _ m => by rw [if_neg (by omega), zero_mul], if_pos rfl, carried_succ, show spell _ 32 68 = _ from this]; omega
end KL.Bf16
