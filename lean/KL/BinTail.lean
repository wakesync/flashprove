-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinTail.lean: what a tail of words reaches at points of E. -/
import KL.FoldTail
namespace KL.Bin
open Finset HashCore Polynomial
theorem point_word (i : ℕ) : ∃ b, point i = .ofB b :=
  ⟨_, ((map_sum Ef.ofBHom (fun l => if i.testBit l then HashPts.be l else 0) _).trans (sum_congr rfl fun _ _ => apply_ite _ _ _ _)).symm⟩
theorem cost_points {ι : Type} (s : Finset ι) (a : ι → ℕ) : ∑ v ∈ s.image fun i => point (a i), Fold.cost v ≤ #s := by
  choose b hb using point_word; simpa only [hb] using Fold.cost_words s fun i => b (a i)
theorem basis_word (c : ℕ) (b : Bf) : ∃ a, basis c (.ofB b) = .ofB a := let ⟨P, _, h⟩ := basis_low c; ⟨_, (h _).symm.trans (aeval_algebraMap_apply E b P)⟩
/-- Rows of words are the polynomials over K. -/
theorem words_poly : (∀ len (w : ℕ → Bf), ∃ Q : Bf[X], ∀ v, enc (fun c => .ofB (w c)) len v = aeval v Q) ∧
    ∀ T : ℕ, T ≤ 2 ^ 32 → ∀ Q : Bf[X], Q.degree < T → ∃ u : ℕ → Bf, ∀ v, enc (fun c => .ofB (u c)) T v = aeval v Q := by
  choose P a b using basis_low
  have value (len) (w : ℕ → Bf) (v) : enc (fun c => .ofB (w c)) len v = aeval v (∑ c ∈ range len, C (w c) * P c) := by simp [enc, b, Ef.algebraMap_eq]
  refine ⟨fun len w => ⟨_, value len w⟩, fun T h Q low => ?_⟩
  obtain ⟨u, e⟩ := onto T (fun c hc => by simpa only [Nat.mod_eq_of_lt (hc.trans_le h)] using a c) Q ((degree_lt_iff_coeff_zero _ _).1 low)
  exact ⟨u, fun v => by rw [value, e]⟩
variable {S : Finset E} {T : ℕ}
theorem words_single (few : ∑ v ∈ S, Fold.cost v < T) (small : T ≤ 2 ^ 32) {b : Bf} (out : .ofB b ∉ S) :
    ∃ u : ℕ → Bf, enc (fun c => .ofB (u c)) T (.ofB b) = 1 ∧ ∀ v ∈ S, enc (fun c => .ofB (u c)) T v = 0 := by
  obtain ⟨M, -, low, zero, ne⟩ := Fold.vanishing S
  obtain ⟨u, hu⟩ := words_poly.2 T small (C (M.eval b)⁻¹ * M) (degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_C_mul_le _ _).trans_lt (by omega))))
  refine ⟨u, ?_, fun v hv => by rw [hu, map_mul, zero v hv, mul_zero]⟩
  rw [hu, ← Ef.algebraMap_eq, aeval_algebraMap_apply, coe_aeval_eq_eval, eval_C_mul, inv_mul_cancel₀ (ne b out), map_one]
theorem basis_add {a k j : ℕ} (dvd : 2 ^ a ∣ k) (lt : j < 2 ^ a) (v : E) : basis (k + j) v = basis k v * basis j v := by
  obtain ⟨b, rfl⟩ := dvd
  rw [basis, basis, basis, ← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  rw [Nat.testBit_two_pow_mul_add _ lt, Nat.testBit_two_pow_mul]
  by_cases h : l < a
  · simp [h, h.not_ge]
  · simp [h, not_lt.1 h, Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h)))]
theorem basis_zero {k c : ℕ} {v : E} (le : k ≤ c) (small : c < 2 ^ 32) (h : basis k v = 0) : basis c v = 0 := by
  obtain ⟨l, -, zero⟩ := prod_eq_zero_iff.1 h
  split at zero; swap; · exact absurd zero one_ne_zero
  obtain ⟨i, up, bit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow ((Nat.ge_two_pow_of_testBit ‹_›).trans le)
  refine prod_eq_zero (i := i) (mem_range.2 (by_contra fun big => by simp [Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 big)))] at bit)) ?_
  rw [if_pos bit]; clear bit
  induction up with | refl => exact zero | step _ ih => rw [level, ih]; simp
theorem poly_reach (few : ∑ v ∈ S, Fold.cost v ≤ T) (small : T ≤ 2 ^ 32) (Q : Bf[X]) : ∃ u : ℕ → Bf, ∀ v ∈ S, enc (fun c => .ofB (u c)) T v = aeval v Q := by
  obtain ⟨M, monic, low, zero, -⟩ := Fold.vanishing S
  obtain ⟨u, hu⟩ := words_poly.2 T small _ ((degree_modByMonic_lt Q monic).trans_le (degree_le_of_natDegree_le (low.trans few)))
  exact ⟨u, fun v hv => by rw [hu, aeval_modByMonic_eq_self_of_root (zero v hv)]⟩
/-- The words from column k on. -/
def late (k : ℕ) (w : ℕ → Bf) (c : ℕ) : E := if k ≤ c then .ofB (w c) else 0
theorem late_zero (w : ℕ → Bf) : late 0 w = fun c => .ofB (w c) := funext fun _ => if_pos (Nat.zero_le _)
/-- **The pad.** The tail takes the message's values on S, and on Z its columns from k on do. -/
theorem pad_reach {Z : Finset E} {k n a len : ℕ} (few : k = 0 ∧ ∑ v ∈ S ∪ Z, Fold.cost v ≤ T ∨ ∑ v ∈ S, Fold.cost v ≤ k ∧ ∑ v ∈ Z, Fold.cost v ≤ n ∧ k + n ≤ T ∧ n ≤ 2 ^ a ∧ 2 ^ a ∣ k ∧ len ≤ 2 ^ 32)
    (small : T ≤ 2 ^ 32) (w : ℕ → Bf) : ∃ u : ℕ → Bf, (∀ v ∈ S, enc (late 0 u) T v = enc (late T w) len v) ∧ ∀ v ∈ Z, enc (late k u) T v = enc (late T w) len v := by
  obtain ⟨D, hD⟩ := words_poly.1 len fun c => if T ≤ c then w c else 0
  replace hD v : enc (late T w) len v = aeval v D := (congrArg (enc · len v) (funext fun c => (apply_ite Ef.ofB ..).symm)).trans (hD v)
  obtain ⟨rfl, few⟩ | ⟨fs, fz, room, low, dvd, short⟩ := few
  · obtain ⟨u, hu⟩ := poly_reach few small D
    exact ⟨u, fun v m => by rw [late_zero, hu v (mem_union_left _ m), hD], fun v m => by rw [late_zero, hu v (mem_union_right _ m), hD]⟩
  obtain ⟨P, -, hP⟩ := basis_low k
  obtain ⟨q, hq⟩ := poly_reach fz (by omega) (D * P ^ (Fintype.card E - 2))
  let high (c : ℕ) : Bf := if k ≤ c ∧ c < k + n then q (c - k) else 0
  have pad (v) : enc (late 0 high) T v = basis k v * enc (fun c => .ofB (q c)) n v := by
    rw [enc, enc, mul_sum, ← sum_subset (s₁ := Ico k (k + n)) (fun c m => by rw [mem_Ico] at m; exact mem_range.2 (by omega)) fun c _ out => by
      rw [late_zero]; beta_reduce; rw [show high c = 0 from if_neg (by simpa using out), Ef.ofB_zero, zero_mul], sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [late_zero]; beta_reduce
    rw [show high (k + j) = q j from (if_pos (by omega)).trans (by rw [Nat.add_sub_cancel_left]), basis_add dvd (this.trans_le low)]; ring
  obtain ⟨U, hU⟩ := words_poly.1 T high
  obtain ⟨lo, hlo⟩ := poly_reach fs (by omega) (D - U)
  have same : late k (fun c => if c < k then lo c else high c) = late 0 high := funext fun c => by
    rcases lt_or_ge c k with g | g; exacts [by simp [late, high, g.not_ge, Ef.ofB_zero], by simp [late, g, g.not_gt]]
  refine ⟨fun c => if c < k then lo c else high c, fun v m => ?_, fun v m => ?_⟩
  · rw [hD, ← sub_add_cancel (aeval v D) (aeval v U), ← map_sub, ← hlo v m, ← hU, enc, enc, enc, show range k = (range T).filter (· < k) by ext; simp; omega, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rcases lt_or_ge c k with g | g; exacts [by simp [late, high, g, g.not_ge, Ef.ofB_zero], by simp [late, g.not_gt]]
  rw [same, pad, hq v m, map_mul, map_pow, hP]
  by_cases zero : basis k v = 0
  · rw [zero, zero_mul]
    refine (sum_eq_zero fun c hc => ?_).symm
    unfold late; split
    · rw [basis_zero (by omega) ((mem_range.1 hc).trans_le short) zero, mul_zero]
    · exact zero_mul _
  · rw [mul_left_comm, ← pow_succ', show Fintype.card E - 2 + 1 = Fintype.card E - 1 by have := Fintype.one_lt_card (α := E); omega, FiniteField.pow_card_sub_one_eq_one _ zero, mul_one, hD]
end KL.Bin
