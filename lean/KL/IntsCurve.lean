-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsCurve.lean: a curve's size from the ends of its cells, and a head's reach from a root. -/
import KL.IntsCheck
namespace KL.Ints
open Finset Spec
variable {c : ℕ → ℕ → ℤ} {H G F C R : ℤ}
def curveAt (c : ℕ → ℕ → ℤ) (p : ℕ → ℤ) : ℤ := formAt c p 0 * formAt c p 1 + formAt c p 2
theorem between {x d A M : ℤ} (h : |x| ≤ C) (h' : |x + d * M| ≤ C) (a : 0 ≤ A ∧ A ≤ M) : |x + d * A| ≤ C := by
  rw [abs_le] at *; rcases le_total 0 d with g | g <;> constructor <;> nlinarith [mul_le_mul_of_nonneg_left a.2 (abs_nonneg d)]
theorem moved (hb : ∀ k < 27, c 1 (k + 1) = 0) (hv : ∀ k < 27, c 2 (k + 1) = H * c 0 (k + 1)) {p q : ℕ → ℤ} (e : ∀ k < 42, 27 ≤ k → q k = p k) :
    curveAt c q = curveAt c p + (formAt c p 1 + H) * ∑ k ∈ range 27, c 0 (k + 1) * (q k - p k) := by
  have s (f) : formAt c q f = formAt c p f + ∑ k ∈ range 27, c f (k + 1) * (q k - p k) := by
    rw [formAt, formAt, add_assoc, sum_subset (range_mono (show 27 ≤ 42 by omega)) fun k a g => by rw [e k (mem_range.1 a) (by simpa using g), sub_self, mul_zero], ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun _ _ => by ring)
  rw [curveAt, s 1, sum_eq_zero fun k g => by rw [hb k (mem_range.1 g), zero_mul], s 0, s 2, sum_congr (f := fun k => c 2 (k + 1) * _) rfl fun k g => by rw [hv k (mem_range.1 g), mul_assoc], ← mul_sum, curveAt]; ring
theorem cells : ∀ j ∈ List.range 85, ∃ n ∈ List.range 18, (∀ k ∈ List.range 14, stepBit stages (2 ^ 15 * j) k = stepBit stages (cellStart n) k) ∧
    0 ≤ left stages (2 ^ 15 * j) ∧ left stages (2 ^ 15 * j) + 2 ^ 15 ≤ 2 ^ cellWidth n ∧ cellWidth n ≤ 27 := by decide +kernel
theorem bit_high {x : ℤ} {m k} (h : 0 ≤ x ∧ x < 2 ^ m) (hk : m ≤ k) : bit x k = 0 := by rw [bit, Int.ediv_eq_zero_of_lt h.1 (h.2.trans_le (two_pow_le hk))]; rfl
attribute [local irreducible] stepBit cellStart left curveAt formAt in
theorem curve_cells (hb : ∀ k < 27, c 1 (k + 1) = 0) (hv : ∀ k < 27, c 2 (k + 1) = H * c 0 (k + 1)) (ha : ∀ k < 27, 0 ≤ c 0 (k + 1) ∧ c 0 (k + 1) * G ≤ 2 ^ k) (hF : 0 ≤ F ∧ R - 2785280 < (F + 1) * G)
    (ends : ∀ s < 2, ∀ n < 19, ∀ u < 2, let p := cellEnd s n u; |curveAt c p + (if n = 18 ∧ u = 1 then 1 - 2 * (s : ℤ) else 0) * (formAt c p 1 + H) * F| ≤ C) {x} (hx : |x| ≤ R) : |curveAt c (stepPlane stages x)| ≤ C := by
  have key (z : ℤ) (h0 : 0 ≤ z) (h1 : z ≤ R) (s : ℕ) (hs : s < 2) : |curveAt c fun k => if s = 0 then sizePlane stages z k else 1 - sizePlane stages z k| ≤ C := by
    have go (n) (hn : n < 19) (M) (st : ∀ k < 14, stepBit stages z k = stepBit stages (cellStart n) k) (hM : ∑ k ∈ range 27, c 0 (k + 1) * bit (left stages z) k ≤ M)
        (top : |curveAt c (cellEnd s n 0) + (1 - 2 * s) * (formAt c (cellEnd s n 0) 1 + H) * M| ≤ C) : |curveAt c fun k => if s = 0 then sizePlane stages z k else 1 - sizePlane stages z k| ≤ C := by
      have := ends s hs n hn 0 (by omega)
      simp only [zero_ne_one, and_false, if_false, zero_mul, add_zero] at this
      rw [moved hb hv (p := cellEnd s n 0) fun k a b => by
          simp only [cellEnd, sizePlane, show ¬k < 27 by omega, if_false]; by_cases q : k = 27 <;> simp only [q, if_true, if_false]; rw [st _ (by omega)],
        sum_congr rfl (g := fun k => (1 - 2 * s) * (c 0 (k + 1) * bit (left stages z) k)) fun k m => by
          simp only [cellEnd, sizePlane, mem_range.1 m, if_true, zero_ne_one, false_and, if_false]; interval_cases s <;> simp, ← mul_sum, ← mul_assoc, mul_comm _ (1 - 2 * (s : ℤ))]
      exact between this top ⟨sum_nonneg fun k m => mul_nonneg (ha k (mem_range.1 m)).1 ((bit_bits _ 27).le (mem_range.1 m)).1, hM⟩
    by_cases g : z < 2785280
    · obtain ⟨⟨j, a, b⟩, u⟩ := same_low (show 0 ≤ z % 2 ^ 15 ∧ z % 2 ^ 15 < 2 ^ 15 by omega) stages (z / 2 ^ 15) (by decide)
      obtain ⟨n, hn, st, l0, l1, wd⟩ := cells (z / 2 ^ 15).toNat (List.mem_range.2 (by omega))
      rw [Int.mul_ediv_add_emod] at b u
      rw [Int.toNat_of_nonneg (by omega)] at st l0 l1
      have hn := List.mem_range.1 hn
      refine go n (by omega) (∑ k ∈ range 27, c 0 (k + 1) * if k < cellWidth n then 1 else 0) (fun k m => u ▸ st k (List.mem_range.2 m)) (sum_le_sum fun k m => mul_le_mul_of_nonneg_left ?_ (ha k (mem_range.1 m)).1) ?_
      · split_ifs with q
        exacts [((bit_bits _ 27).le (mem_range.1 m)).2, (bit_high (m := cellWidth n) (by omega) (by omega)).le]
      · have := ends s hs n (by omega) 1 (by omega)
        simp only [show n ≠ 18 by omega, false_and, if_false, zero_mul, add_zero] at this
        rwa [moved hb hv (p := cellEnd s n 0) fun k a b => by simp only [cellEnd, show ¬k < 27 by omega, if_false],
          sum_congr rfl (g := fun k => (1 - 2 * s) * (c 0 (k + 1) * if k < cellWidth n then 1 else 0)) fun k m => by
            simp only [cellEnd, mem_range.1 m, if_true, zero_ne_one, false_and, if_false, true_and, hn]; interval_cases s <;> split_ifs <;> simp_all, ← mul_sum, ← mul_assoc, mul_comm _ (1 - 2 * (s : ℤ))] at this
    · have a := same_far (show 0 ≤ z - 2785280 by omega) stages
      rw [show total stages = 2785280 by decide, add_sub_cancel] at a
      have G0 : 0 < G := by nlinarith
      refine go 18 (by omega) F (fun k _ => by rw [a.2, show cellStart 18 = 2785280 by decide +kernel]) ?_ ?_
      · have : (∑ k ∈ range 27, c 0 (k + 1) * bit (left stages z) k) * G ≤ z - 2785280 := by
          rw [sum_mul, a.1]
          refine (sum_le_sum fun k m => ?_).trans (show ∑ k ∈ range 27, 2 ^ k * bit (z - 2785280) k ≤ _ from (spell_bit _ 27).trans_le (by omega))
          rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (ha k (mem_range.1 m)).2 ((bit_bits _ 27).le (mem_range.1 m)).1
        nlinarith
      · simpa [show cellEnd s 18 1 = cellEnd s 18 0 from funext fun _ => by simp [cellEnd]] using ends s hs 18 (by omega) 1 (by omega)
  have := abs_le.1 hx
  unfold stepPlane; by_cases g : x < 0 <;> simp only [g, if_true, if_false]
  exacts [key _ (by omega) (by omega) 1 (by omega), key _ (by omega) (by omega) 0 (by omega)]

/-- y are a head's lines under the gauge, f its first sums, and s its scales. -/
theorem reach_root {y : ℕ → ℕ → ℕ → ℤ} {f s : ℕ → ℤ} {root : ℕ → ℕ → ℤ} {r : ℤ} {width n : ℕ} (h : ∀ i < 128, ∀ j < 128, |(r * r - 2048 * r) * (if i = j then 1 else 0) -
    s i * s j * (n * ∑ a ∈ range 3, ∑ k ∈ range width, y i a k * y j a k + f i * f j) - ∑ k ∈ range 128, root i k * root j k| ≤ 16 * r) :
    ∑ i ∈ range 128, (s i * f i) ^ 2 ≤ r ^ 2 ∧ ∀ m : ℕ → ℕ → ℤ, 0 < n → n * ∑ i ∈ range 128, (s i * ∑ a ∈ range 3, ∑ k ∈ range width, m a k * y i a k) ^ 2 ≤ r ^ 2 * ∑ a ∈ range 3, ∑ k ∈ range width, m a k ^ 2 := by
  have s := stretch (n := 128) (most := r ^ 2) (root := root) (s := insertNone (range n ×ˢ range 3 ×ˢ range width)) (Y := fun i k => s i * k.elim (f i) fun q => y i q.2.1 q.2.2)
    (gram := fun i j => s i * s j * (n * ∑ a ∈ range 3, ∑ k ∈ range width, y i a k * y j a k + f i * f j)) (decide_eq_true fun i hi => by
      have := abs_le.1 (h i hi i hi)
      refine (sum_le_sum (g := fun j => if j = i then 0 else 16 * r) fun j m => ?_).trans ?_
      · split_ifs with q; · rfl
        simpa [Ne.symm q] using h i hi j (mem_range.1 m)
      · rw [← add_sum_erase _ _ (mem_range.2 hi), if_pos rfl, sum_congr rfl fun j m => if_neg (ne_of_mem_erase m), sum_const, card_erase_of_mem (mem_range.2 hi)]
        simp only [if_true, card_range, nsmul_eq_mul] at this ⊢; push_cast; nlinarith) (fun i _ j _ => by
      simp only [sum_insertNone, Option.elim, sum_product, sum_const, card_range, nsmul_eq_mul, mul_mul_mul_comm (s i), ← mul_sum]; ring) (sq_nonneg r)
  refine ⟨by simpa [sum_insertNone] using s fun k => k.elim 1 0, fun m hn => ?_⟩
  have := s fun k => k.elim 0 fun q => m q.2.1 q.2.2
  simp only [sum_insertNone, Option.elim, sum_product, sum_const, card_range, nsmul_eq_mul, mul_left_comm _ (‹ℕ → ℤ› _), ← mul_sum, mul_pow, zero_mul, zero_add] at this ⊢
  simp only [mul_left_comm _ ((n : ℤ) ^ 2), ← mul_sum] at this
  exact le_of_mul_le_mul_left (by linarith) (Int.natCast_pos.2 hn)
end KL.Ints
