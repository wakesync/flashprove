-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldTail.lean: what the tail of a folded tree reaches. -/
import KL.BinField
import KL.FoldList
noncomputable section
namespace KL.Fold
open Finset HashCore Polynomial
/-- The words that a value at v shows. -/
def cost (v : E) : ℕ := (minpoly Bf v).natDegree
theorem cost_le (v : E) : cost v ≤ extTop + 1 := by
  have := Module.card_eq_pow_finrank (K := Bf) (V := E)
  rw [Ef.card_eq, Bf.card_eq, ← pow_mul, Nat.pow_right_inj (by omega)] at this
  exact (minpoly.natDegree_le (A := Bf) v).trans (by omega)
theorem cost_word (b : Bf) : cost (.ofB b) = 1 := by rw [cost, ← Ef.algebraMap_eq, minpoly.eq_X_sub_C, natDegree_X_sub_C]
theorem cost_union (A B : Finset E) : ∑ v ∈ A ∪ B, cost v ≤ ∑ v ∈ A, cost v + ∑ v ∈ B, cost v := (Nat.le_add_right _ _).trans_eq sum_union_inter
theorem cost_list (l : List E) : ∑ v ∈ l.toFinset, cost v ≤ (l.map cost).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.toFinset_cons, List.map_cons, List.sum_cons, insert_eq]; exact (cost_union _ _).trans (by simpa using ih)
theorem cost_words {ι : Type} (s : Finset ι) (b : ι → Bf) : ∑ v ∈ s.image fun i => Ef.ofB (b i), cost v ≤ #s :=
  (sum_le_card_nsmul _ _ 1 fun v m => by obtain ⟨i, -, rfl⟩ := mem_image.1 m; exact (cost_word _).le).trans (by simpa using card_image_le)
theorem vanishing (S : Finset E) : ∃ M : Bf[X], M.Monic ∧ M.natDegree ≤ ∑ v ∈ S, cost v ∧ (∀ v ∈ S, aeval v M = 0) ∧ ∀ b, .ofB b ∉ S → M.eval b ≠ 0 := by
  have whole (v : E) : IsIntegral Bf v := .of_finite _ _
  refine ⟨∏ v ∈ S, minpoly Bf v, monic_prod_of_monic _ _ fun v _ => minpoly.monic (whole v), natDegree_prod_le _ _,
    fun v hv => (map_prod _ _ _).trans (prod_eq_zero hv (minpoly.aeval _ _)), fun b out => ?_⟩
  rw [eval_prod]
  exact prod_ne_zero_iff.2 fun v hv e => out (by rwa [← Ef.algebraMap_eq, minpoly.root (whole v) e])
theorem evK_coeff {Q : Bf[X]} {T : ℕ} (h : Q.degree < T) (v : E) : evK T Q.coeff v = aeval v Q := by
  rw [aeval_def, eval₂_eq_sum_range' _ (n := T + 1) ((natDegree_le_iff_degree_le.2 h.le).trans_lt T.lt_succ_self), sum_range_succ, coeff_eq_zero_of_degree_lt h, map_zero, zero_mul, add_zero]; rfl
theorem evK_poly (k c) (v : E) : evK k c v = aeval v (toPoly k c) := by simp [evK, toPoly, Ef.algebraMap_eq]
variable {S : Finset E} {T : ℕ}
theorem reach (few : ∑ v ∈ S, cost v ≤ T) (Q : Bf[X]) : ∃ u : ℕ → Bf, ∀ v ∈ S, evK T u v = aeval v Q := by
  obtain ⟨M, monic, low, zero, -⟩ := vanishing S
  exact ⟨_, fun v hv => by rw [evK_coeff ((degree_modByMonic_lt Q monic).trans_le (degree_le_of_natDegree_le (low.trans few))), aeval_modByMonic_eq_self_of_root (zero v hv)]⟩
theorem evK_split (k n : ℕ) (c : ℕ → Bf) (v : E) : evK (k + n) c v = evK k c v + evK (k + n) (past k c) v := by rw [evK_past, evK, sum_range_add]; rfl
theorem evK_shift (k n : ℕ) (c : ℕ → Bf) (v : E) : evK (k + n) (past k c) v = v ^ k * evK n (c <| k + ·) v := by
  rw [evK_past, evK, mul_sum]; exact sum_congr rfl fun _ _ => by ring
/-- **The pad.** A tail of T words takes the values of any load on S, and without its first k words on Z. -/
theorem pad_reach {Z : Finset E} {k len : ℕ} (few : k = 0 ∧ ∑ v ∈ S ∪ Z, cost v ≤ T ∨ ∑ v ∈ S, cost v ≤ k ∧ ∑ v ∈ Z, cost v + k ≤ T) (long : T ≤ len) (w : ℕ → Bf) :
    ∃ u : ℕ → Bf, (∀ v ∈ S, evK T u v = evK len (past T w) v) ∧ ∀ v ∈ Z, evK T (past k u) v = evK len (past T w) v := by
  rcases few with ⟨rfl, few⟩ | ⟨fs, fz⟩
  · obtain ⟨u, hu⟩ := reach few (toPoly len (past T w))
    exact ⟨u, fun v m => (hu v (mem_union_left _ m)).trans (evK_poly ..).symm, fun v m => by rw [past_none, hu v (mem_union_right _ m), evK_poly]⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ T by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le long
  obtain ⟨hi, hhi⟩ := reach (S := Z) (T := n) (by omega) (X ^ n * toPoly m (w <| k + n + ·))
  obtain ⟨lo, hlo⟩ := reach fs (toPoly (k + n + m) (past (k + n) w) - X ^ k * toPoly n hi)
  have late v : evK (k + n) (past k fun c => if c < k then lo c else hi (c - k)) v = v ^ k * evK n hi v := by simp [evK_shift]
  refine ⟨fun c => if c < k then lo c else hi (c - k), fun v hv => ?_, fun v hv => ?_⟩
  · rw [evK_split, late, ← eq_sub_iff_add_eq, evK_poly (k + n + m), evK_poly n]
    exact (sum_congr rfl fun c hc => by simp only [if_pos (mem_range.1 hc)]).trans ((hlo v hv).trans (by simp))
  · rw [late, hhi v hv, evK_shift, evK_poly m]; simp [pow_add, mul_assoc]
theorem single (few : ∑ v ∈ S, cost v < T) {b : Bf} (out : .ofB b ∉ S) : ∃ u : ℕ → Bf, evK T u (.ofB b) = 1 ∧ ∀ v ∈ S, evK T u v = 0 := by
  obtain ⟨M, -, low, zero, ne⟩ := vanishing S
  have small : (C (M.eval b)⁻¹ * M).degree < T := degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_C_mul_le _ _).trans_lt (by omega)))
  refine ⟨_, ?_, fun v hv => by rw [evK_coeff small, map_mul, zero v hv, mul_zero]⟩
  rw [evK_coeff small, ← Ef.algebraMap_eq, aeval_algebraMap_apply, coe_aeval_eq_eval, eval_C_mul, inv_mul_cancel₀ (ne b out), map_one]
/-- Any 16 values at a leaf, and 0 on S. -/
theorem leaf_free (few : ∑ v ∈ S, cost v + 16 ≤ T) {a : ℕ} (ha : a < 2 ^ 31) (out : ∀ r < 16, .ofB (pt a r) ∉ S) (d : ℕ → Bf) :
    ∃ u : ℕ → Bf, (∀ r < 16, evK T u (.ofB (pt a r)) = .ofB (d r)) ∧ ∀ v ∈ S, evK T u v = 0 := by
  choose! u one zero using fun r (hr : r < 16) => single (S := S ∪ ((range 16).erase r).image fun i => .ofB (pt a i)) (T := T) (b := pt a r)
    ((cost_union _ _).trans_lt ((Nat.add_le_add_left (cost_words ((range 16).erase r) (pt a)) _).trans_lt (by rw [card_erase_of_mem (mem_range.2 hr), card_range]; omega))) fun m => by
      rcases mem_union.1 m with m | m
      · exact out r hr m
      · obtain ⟨i, hi, e⟩ := mem_image.1 m
        exact (mem_erase.1 hi).1 (pt_inj ha ha (mem_range.1 (mem_erase.1 hi).2) hr (Ef.ofB_injective e)).2
  have mix (v) : evK T (fun c => ∑ r ∈ range 16, u r c * d r) v = ∑ r ∈ range 16, evK T (u r) v * .ofB (d r) := by
    simp only [evK, show Ef.ofB = Ef.ofBHom from rfl, map_sum, map_mul, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  refine ⟨_, fun r hr => (mix _).trans ?_, fun v hv => (mix _).trans (sum_eq_zero fun r hr => by rw [zero r (mem_range.1 hr) v (mem_union_left _ hv), zero_mul])⟩
  rw [sum_eq_single_of_mem r (mem_range.2 hr) fun i hi ne => by rw [zero i (mem_range.1 hi) _ (mem_union_right _ (mem_image_of_mem _ (mem_erase.2 ⟨ne.symm, mem_range.2 hr⟩))), zero_mul], one r hr, one_mul]
/-- The same by the first k words alone. -/
theorem leaf_coins {k : ℕ} (few : ∑ v ∈ S, cost v + 16 ≤ k) (le : k ≤ T) {a : ℕ} (ha : a < 2 ^ 31) (out : ∀ r < 16, .ofB (pt a r) ∉ S) (d : ℕ → Bf) :
    ∃ u : ℕ → Bf, (∀ r < 16, evK T u (.ofB (pt a r)) = .ofB (d r)) ∧ (∀ v ∈ S, evK T u v = 0) ∧ ∀ c, k ≤ c → u c = 0 := by
  obtain ⟨u, one, zero⟩ := leaf_free few ha out d
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  have same v : evK (k + n) (fun c => if c < k then u c else 0) v = evK k u v := by
    rw [evK_split, evK_past, sum_eq_zero fun c _ => by rw [if_neg (by omega), Ef.ofB_zero, zero_mul], add_zero]
    exact sum_congr rfl fun c hc => by simp only [if_pos (mem_range.1 hc)]
  exact ⟨_, fun r hr => (same _).trans (one r hr), fun v hv => (same v).trans (zero v hv), fun c hc => if_neg hc.not_gt⟩
end KL.Fold
