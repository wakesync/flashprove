-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HzSort.lean: THE LAW OF A SORTED ORDER.

HZ.sort_law: n keys uniform below M, sorted with ties by number (Mathlib's Tuple.sort): (share of the keys that sort by σ) * n! is at most
exp(n^2 / (2 M)).
-/
import Theory.Hl1.HzDist
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Sym.Card

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HZ
open Finset
open scoped Classical

/-! ## The sort -/

theorem sorted_eq {n M : ℕ} {f f' : Fin n → Fin M} (hf : Monotone f) (hf' : Monotone f') (h : (univ.val.map f) = univ.val.map f') : f = f' := by
  have h1 : (List.ofFn f : Multiset (Fin M)) = List.ofFn f' := by
    have e : ∀ g : Fin n → Fin M, ((List.ofFn g : List (Fin M)) : Multiset (Fin M)) = univ.val.map g := fun g => by
      rw [List.ofFn_eq_map, ← Multiset.map_coe]
      rfl
    rw [e, e, h]
  have h2 : (List.ofFn f).Perm (List.ofFn f') := Multiset.coe_eq_coe.1 h1
  have h3 : List.ofFn f = List.ofFn f' := List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h h' => le_antisymm h h')
    (List.pairwise_ofFn.2 fun i j hij => hf hij.le) (List.pairwise_ofFn.2 fun i j hij => hf' hij.le) h2
  exact List.ofFn_injective h3

/-- At most C(M + n - 1, n) key vectors sort by one permutation. -/
theorem sort_count (n M : ℕ) (σ : Equiv.Perm (Fin n)) : #{k : Fin n → Fin M | Tuple.sort k = σ} ≤ (M + n - 1).choose n := by
  have h := Sym.card_sym_eq_choose (α := Fin M) n
  rw [Fintype.card_fin] at h
  rw [← h, ← card_univ]
  refine card_le_card_of_injOn (fun k => (⟨univ.val.map k, by simp⟩ : Sym (Fin M) n)) (fun _ _ => mem_univ _) ?_
  intro k hk k' hk' hkk
  have h1 : Tuple.sort k = σ := (mem_filter.1 (mem_coe.1 hk)).2
  have h2 : Tuple.sort k' = σ := (mem_filter.1 (mem_coe.1 hk')).2
  have h3 : univ.val.map k = univ.val.map k' := congrArg Subtype.val hkk
  have hperm : ∀ g : Fin n → Fin M, univ.val.map (g ∘ σ) = univ.val.map g := fun g => by
    rw [← Multiset.map_map]
    congr 1
    have := congrArg Finset.val (map_univ_equiv σ)
    exact this
  have h4 : k ∘ σ = k' ∘ σ := sorted_eq (h1 ▸ Tuple.monotone_sort k) (h2 ▸ Tuple.monotone_sort k') (by rw [hperm, hperm, h3])
  funext j
  have := congrFun h4 (σ.symm j)
  simpa using this

theorem asc_le (n M : ℕ) (hM : 0 < M) : ((M + n - 1).choose n * n.factorial : ℝ) ≤ (M : ℝ) ^ n * Real.exp ((n : ℝ) ^ 2 / (2 * M)) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((M + n - 1).choose n * n.factorial : ℝ) = ∏ i ∈ range n, ((M : ℝ) + i) := by
    have h2 : (M + n - 1).choose n * n.factorial = M.ascFactorial n := by
      rw [mul_comm, Nat.ascFactorial_eq_factorial_mul_choose']
    have h3 := congrArg (Nat.cast : ℕ → ℝ) h2
    push_cast at h3
    rw [h3, Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  have h4 : ∀ m : ℕ, ∏ i ∈ range m, ((M : ℝ) + i) ≤ (M : ℝ) ^ m * Real.exp ((m : ℝ) ^ 2 / (2 * M)) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, pow_succ]
      have h5 : (M : ℝ) + m ≤ M * Real.exp ((m : ℝ) / M) := by
        have h6 := Real.add_one_le_exp ((m : ℝ) / M)
        calc (M : ℝ) + m = M * ((m : ℝ) / M + 1) := by field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h6 hMr.le
      have h7 : Real.exp ((m : ℝ) ^ 2 / (2 * M)) * Real.exp ((m : ℝ) / M) ≤ Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 / (2 * M)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [div_add_div _ _ (by positivity) hMr.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith [mul_pos hMr hMr, mul_nonneg hm hMr.le, mul_pos (mul_pos hMr hMr) hMr, mul_pos hMr (mul_pos hMr (by norm_num : (0:ℝ) < 2))]
      calc (∏ i ∈ range m, ((M : ℝ) + i)) * (M + m) ≤ ((M : ℝ) ^ m * Real.exp ((m : ℝ) ^ 2 / (2 * M))) * (M * Real.exp ((m : ℝ) / M)) :=
            mul_le_mul ih h5 (by positivity) (by positivity)
        _ = (M : ℝ) ^ m * M * (Real.exp ((m : ℝ) ^ 2 / (2 * M)) * Real.exp ((m : ℝ) / M)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  rw [h1]
  exact h4 n

/-- **THE SORT'S LAW.** -/
theorem sort_law (n M : ℕ) (hM : 0 < M) (σ : Equiv.Perm (Fin n)) :
    share (fun k : Fin n → Fin M => Tuple.sort k = σ) * (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) ^ 2 / (2 * M)) := by
  have hMr : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (by exact_mod_cast hM) n
  rw [share_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [div_mul_eq_mul_div, div_le_iff₀ hMr]
  have h1 : ((#{k : Fin n → Fin M | Tuple.sort k = σ} : ℕ) : ℝ) ≤ ((M + n - 1).choose n : ℝ) := by exact_mod_cast sort_count n M σ
  calc _ ≤ ((M + n - 1).choose n : ℝ) * n.factorial := mul_le_mul_of_nonneg_right (by convert! h1) (Nat.cast_nonneg _)
    _ ≤ _ := asc_le n M hM
    _ = _ := mul_comm _ _

end HZ
