-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Turns.Base
open KL KL.Says KL.Eval.Int
namespace Consts
/-- What the checks read of a table of angles. -/
structure Table (base A rows : ℕ) (most : ℤ) (cos sin : Array ℤ) : Prop where
  (size : cos.size = 64 * rows) (size' : sin.size = 64 * rows) (first : cos.getD 0 0 = A) (near : rotaryOk base cos sin)
  (small : Ten.within cos (2 ^ 13)) (small' : Ten.within sin (2 ^ 13)) (some : (cos.zip sin).all (· ≠ (0, 0)))
  le : ∀ k, cos.getD k 0 ^ 2 + sin.getD k 0 ^ 2 ≤ most
  top : ∀ n, 65536 ≤ n → (List.range n).foldl (fun m k => max m (cos.getD k 0 ^ 2 + sin.getD k 0 ^ 2)) 0 = most
theorem column_of {A a b z c s} : ∀ n t w, (∀ i < n, fine A a b (t + i) (turned z w i) ∧ c (t + i) = near A (turned z w i).re ∧ s (t + i) = near A (turned z w i).im) → Says.column A c s z n t w
  | 0, _, _, _ => rfl
  | n + 1, t, w, h => by
    obtain ⟨f, x, y⟩ := h 0 n.succ_pos
    refine Bool.and_eq_true_iff.2 ⟨decide_eq_true ?_, column_of n _ _ fun i k => by simpa only [Nat.add_assoc, Nat.add_comm 1] using! h (i + 1) (Nat.succ_lt_succ k)⟩
    rw [Nat.add_zero] at x y; rw [x, y]; exact f.1
theorem fold_most {f : ℕ → ℤ} {M} (le : ∀ k, f k ≤ M) : ∀ (l : List ℕ) a, a ≤ M → (a = M ∨ ∃ k ∈ l, f k = M) → l.foldl (fun m k => max m (f k)) a = M
  | [], _, _, h => by simpa using h
  | k :: l, a, x, h => fold_most le l _ (max_le x (le k)) (by beta_reduce; have := le k; rcases h with h | ⟨j, _ | ⟨_, m⟩, e⟩; exacts [.inl (by omega), .inl (by omega), .inr ⟨j, m, e⟩])
theorem table {base A rows : ℕ} {M : ℤ} (all : ∀ p < 64, columnOk base A rows M M p) (sizes : 1 ≤ base ∧ 512 ≤ A ∧ 1024 ≤ rows ∧ 0 ≤ M ∧ M ≤ 2 ^ 26)
    (top : ∃ k < 65536, (entry base A (k / 64) (k % 64)).1 ^ 2 + (entry base A (k / 64) (k % 64)).2 ^ 2 = M) :
    Table base A rows M ((angles base A rows).map (·.1)) ((angles base A rows).map (·.2)) := by
  simp only [columnOk, force_eq, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at all
  have size := angles_size base A rows
  have c {k} (h : k < 64 * rows) (f : ℤ × ℤ → ℤ) : ((angles base A rows).map f).getD k 0 = f (entry base A (k / 64) (k % 64)) := by simp [angles_at h]
  have f {k} (h : k < 64 * rows) : let q := entry base A (k / 64) (k % 64); 0 < q.1 * q.1 + q.2 * q.2 ∧ q.1 * q.1 + q.2 * q.2 ≤ M := by
    have := (along_ok _ _ _ (all _ (Nat.mod_lt k (by omega))).2 (k / 64) (by omega)).2; rwa [ite_self] at this
  have mem {q} (m : q ∈ angles base A rows) : 0 < q.1 * q.1 + q.2 * q.2 ∧ q.1 * q.1 + q.2 * q.2 ≤ M := by
    obtain ⟨k, h, rfl⟩ := Array.getElem_of_mem m
    rw [(Array.getElem?_eq_some_iff.1 (angles_at (size ▸ h))).2]; exact f (size ▸ h)
  have zero : ((angles base A rows).map (·.1)).getD 0 0 = A := by
    rw [c (by omega)]; show (2 * A * Says.one + Says.one) / (2 * Says.one) = A; unfold Says.one; omega
  have le k : ((angles base A rows).map (·.1)).getD k 0 ^ 2 + ((angles base A rows).map (·.2)).getD k 0 ^ 2 ≤ M := by
    by_cases h : k < 64 * rows
    · rw [c h, c h, sq, sq]; exact (f h).2
    · simpa [size, h] using sizes.2.2.2.1
  refine ⟨by simpa, by simpa, zero, ?_, ?_, ?_, ?_, le, fun n h => fold_most le _ _ sizes.2.2.2.1 (.inr ?_)⟩
  · simp only [rotaryOk, zero, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Array.size_map, size, Nat.mul_div_cancel_left _ (show 0 < 64 by omega)]
    refine ⟨⟨sizes.1, by exact_mod_cast sizes.2.1⟩, fun p h => ⟨(all p h).1, column_of _ _ _ fun i k => ⟨along_ok _ _ _ (all p h).2 i k, ?_⟩⟩⟩
    rw [c (by omega), c (by omega), show (64 * (0 + i) + p) / 64 = i by omega, show (64 * (0 + i) + p) % 64 = p by omega]; exact ⟨rfl, rfl⟩
  iterate 2
    simp only [Ten.within, Array.all_eq_true', Array.mem_map, decide_eq_true_eq]; rintro _ ⟨q, m, rfl⟩
    have := (mem m).2; exact abs_le_of_sq_le_sq (by nlinarith [sizes.2.2.2.2, mul_self_nonneg q.1, mul_self_nonneg q.2]) (by omega)
  · rw [Array.zip_map', Array.all_eq_true']; simp only [Array.mem_map, decide_eq_true_eq]; rintro _ ⟨q, m, rfl⟩ e
    have := (mem m).1; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2] at this; omega
  · obtain ⟨k, x, e⟩ := top; exact ⟨k, List.mem_range.2 (by omega), by rwa [c (by omega), c (by omega)]⟩
end Consts
