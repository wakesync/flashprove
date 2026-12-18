-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PrimeCells.lean: positions in distinct cells hit a set no more often than free ones. -/
import KL.PrimeMean
namespace KL
open Finset
open scoped ENNReal NNRat

namespace Cells
theorem tangent {u w : ℚ} (hu : 0 ≤ u) (hw : 0 ≤ w) : ∀ t : ℕ, (u + t * (u - w)) * w ^ t ≤ u ^ (t + 1)
  | 0 => by simp
  | t + 1 => by
    have h1 := mul_le_mul_of_nonneg_right (tangent hu hw t) hu
    have h2 : 0 ≤ ((t : ℚ) + 1) * w ^ t * (u - w) ^ 2 := by positivity
    rw [pow_succ u (t + 1), pow_succ w]; push_cast; nlinarith
/-- The step of Maclaurin's inequality. -/
theorem maclaurin (a : ℕ → ℚ) (ha : ∀ i, 0 ≤ a i) {m t : ℕ} (h : t ≤ m) :
    ∑ i ∈ range (m + 1), a i * ((∑ j ∈ range (m + 1), a j - a i) / m) ^ t ≤ (m + 1 : ℕ) * ((∑ j ∈ range (m + 1), a j) / (m + 1 : ℕ)) ^ (t + 1) := by
  rcases m.eq_zero_or_pos with rfl | m0
  · simp [Nat.le_zero.1 h]
  have m1 : (0 : ℚ) < m := by exact_mod_cast m0
  have tm : (0 : ℚ) ≤ m - t := sub_nonneg.2 (by exact_mod_cast h)
  obtain ⟨u, hu⟩ : ∃ u, u = (∑ j ∈ range (m + 1), a j) / (m + 1 : ℕ) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := hu ▸ div_nonneg (sum_nonneg fun i _ => ha i) (Nat.cast_nonneg _)
  have hA : ∑ j ∈ range (m + 1), a j = (m + 1) * u := by rw [hu]; push_cast; field_simp
  rw [← hu]
  refine (sum_le_sum (g := fun i => u ^ (t + 1) + (m - t) / m * u ^ t * (a i - u)) fun i hi => ?_).trans_eq ?_
  · have w0 := div_nonneg (sub_nonneg.2 (single_le_sum (fun i _ => ha i) hi)) m1.le
    have e : a i = u + m * (u - (∑ j ∈ range (m + 1), a j - a i) / m) := by rw [hA]; field_simp; ring
    generalize (∑ j ∈ range (m + 1), a j - a i) / m = w at *
    have h1 := tangent u0 w0 t
    have h2 : (u - w) * w ^ t ≤ (u - w) * u ^ t := by
      rcases le_total w u with g | g
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w0 g t) (sub_nonneg.2 g)
      · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ u0 g t) (sub_nonpos.2 g)
    have h3 := mul_le_mul_of_nonneg_left h2 tm
    rw [e, show ((m : ℚ) - t) / m * u ^ t * (u + m * (u - w) - u) = (m - t) * ((u - w) * u ^ t) by field_simp; ring]
    linarith
  · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hA]; simp
theorem sum_cells {cell : ℕ} (f : ℕ → ℕ → ℚ) : ∀ m, ∑ v ∈ range (m * cell), f (v / cell) (v % cell) = ∑ i ∈ range m, ∑ o ∈ range cell, f i o
  | 0 => by simp
  | m + 1 => by
    rw [add_one_mul, sum_range_add, sum_cells f m, sum_range_succ]
    refine congrArg _ (sum_congr rfl fun o ho => ?_)
    have := mem_range.1 ho
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, add_zero]
theorem sum_swap (s : ℕ → ℚ) (entry : ℕ → ℕ) (q : ℕ) {m j : ℕ} (h : j < m + 1) :
    ∑ i ∈ range m, s (if q + 1 + i = q + j then entry q else entry (q + 1 + i)) = ∑ i ∈ range (m + 1), s (entry (q + i)) - s (entry (q + j)) := by
  rw [sum_range_succ', add_sub_assoc]
  rcases j with _ | j
  · rw [sub_self, add_zero (M := ℚ)]; exact sum_congr rfl fun i _ => by rw [if_neg (by omega), add_right_comm, add_assoc]
  · rw [← sum_ite_eq_of_mem' (range m) j (fun _ => s (entry (q + 0)) - s (entry (q + (j + 1)))) (mem_range.2 (by omega)), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : i = j
    · rw [if_pos (by omega), if_pos e, e]; simp
    · rw [if_neg (by omega), if_neg e, add_zero, add_right_comm, add_assoc]
variable {n cell : ℕ}
theorem congr {x y : ℕ → ℕ} : ∀ left q entry, (∀ i, q ≤ i → x i = y i) → cellsFrom n cell x left q entry = cellsFrom n cell y left q entry
  | 0, _, _, _ => rfl
  | left + 1, q, entry, h => by simp only [cellsFrom, h q le_rfl]; rw [congr left _ _ fun i hi => h i (by omega)]
theorem law {T : ℕ} (hT : T = 2 ^ 256) (hn : n ≤ 2 ^ 60) (c0 : 0 < cell) (G : ℕ → Prop) (r : ℕ) : ∀ left m q entry, left ≤ m → n = (q + m) * cell →
    meanQ T (r + left) (fun x => ind (∀ a ∈ cellsFrom n cell (fun i => x (i - q)) left q entry, G a)) ≤
      (1 + 1 / 2 ^ 125) ^ left * ((∑ i ∈ range m, (∑ o ∈ range cell, ind (G (cell * entry (q + i) + o))) / cell) / m) ^ left
  | 0, _, _, _, _, _ => by simpa using (meanQ_mono _ fun _ => ind_le_one _).trans_eq (meanQ_const (by omega) 1 r)
  | left + 1, m + 1, q, entry, h, e => by
    let s (c : ℕ) : ℚ := (∑ o ∈ range cell, ind (G (cell * c + o))) / cell
    have s0 (c) : 0 ≤ s c := div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _)
    have rest : n - q * cell = (m + 1) * cell := by rw [e, add_mul, Nat.add_sub_cancel_left]
    have N0 : 0 < (m + 1) * cell := by positivity
    let B (j : ℕ) : ℚ := if j < m + 1 then ((∑ i ∈ range (m + 1), s (entry (q + i)) - s (entry (q + j))) / m) ^ left else 0
    have B0 (j) : 0 ≤ B j := by
      simp only [B]; split
      · exact pow_nonneg (div_nonneg (sub_nonneg.2 (single_le_sum (f := fun i => s (entry (q + i))) (fun _ _ => s0 _) (mem_range.2 ‹_›))) (Nat.cast_nonneg _)) _
      · rfl
    have T1 : (0 : ℚ) < T := by exact_mod_cast (by omega : 0 < T)
    have c1 : (0 : ℚ) < cell := by exact_mod_cast c0
    have h1 := sum_mod_le T N0 (fun v => ind (G (cell * entry (q + v / cell) + v % cell)) * B (v / cell)) fun _ => mul_nonneg (ind_nonneg _) (B0 _)
    rw [sum_cells fun j o => ind (G (cell * entry (q + j) + o)) * B j,
      sum_congr (s₁ := range (m + 1)) rfl (g := fun j => cell * (s (entry (q + j)) * ((∑ i ∈ range (m + 1), s (entry (q + i)) - s (entry (q + j))) / m) ^ left)) fun j hj => by
        rw [← sum_mul, ← mul_assoc, mul_div_cancel₀ _ c1.ne']; exact congrArg _ (if_pos (mem_range.1 hj)), ← mul_sum] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (maclaurin (fun i => s (entry (q + i))) (fun _ => s0 _) (Nat.le_of_succ_le_succ h)) c1.le) (Nat.cast_nonneg _))
    have h3 : ((T / ((m + 1) * cell) + 1 : ℕ) : ℚ) * ((m + 1) * cell : ℕ) ≤ (1 + 1 / 2 ^ 125) * T := by
      rw [one_add_div (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← Nat.cast_mul, add_one_mul (T / _)]
      have := Nat.div_mul_le_self T ((m + 1) * cell)
      exact_mod_cast (by omega)
    have u0 : 0 ≤ ((∑ i ∈ range (m + 1), s (entry (q + i))) / (m + 1 : ℕ)) ^ (left + 1) := pow_nonneg (div_nonneg (sum_nonneg fun _ _ => s0 _) (Nat.cast_nonneg _)) _
    have h4 := h2.trans (le_of_eq_of_le (by rw [Nat.cast_mul]; ring) (mul_le_mul_of_nonneg_right h3 u0))
    rw [← add_assoc, meanQ, div_le_iff₀ T1]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h4 (show (0 : ℚ) ≤ (1 + 1 / 2 ^ 125) ^ left by positivity)).trans_eq (by simp only [s]; ring))
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    have j1 : a % ((m + 1) * cell) / cell < m + 1 := Nat.div_lt_of_lt_mul ((Nat.mod_lt _ N0).trans_eq (mul_comm _ _))
    have ih := law hT hn c0 G r left m (q + 1) (fun i => if i = q + a % ((m + 1) * cell) / cell then entry q else entry i) (by omega) (by rw [e]; ring)
    rw [sum_swap s entry q j1] at ih
    simp only [B, if_pos j1]
    rw [mul_left_comm]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ih (ind_nonneg _))
    rw [← meanQ_mul]
    refine congrArg _ (funext fun x => ?_)
    simp only [cellsFrom, Nat.sub_self, ahead, rest, List.forall_mem_cons, ind_and]
    rw [congr (y := fun i => x (i - (q + 1))) left (q + 1) _ fun i hi => by rw [show i - q = i - (q + 1) + 1 by omega]]
theorem apart (c0 : 0 < cell) {C : ℕ} (e : n = C * cell) (x : ℕ → ℕ) : ∀ left q entry, q + left ≤ C → (∀ i j, q ≤ i → q ≤ j → entry i = entry j → i = j) →
    ((cellsFrom n cell x left q entry).map (· / cell)).Nodup ∧ ∀ a ∈ cellsFrom n cell x left q entry, ∃ i, q ≤ i ∧ i < C ∧ a / cell = entry i
  | 0, _, _, _, _ => by simp [cellsFrom]
  | left + 1, q, entry, h, inj => by
    have j1 : x q % (n - q * cell) / cell < C - q := Nat.div_lt_of_lt_mul (by
      rw [e, ← Nat.sub_mul, mul_comm cell]; exact Nat.mod_lt _ (Nat.mul_pos (by omega) c0))
    simp only [cellsFrom, List.map_cons, List.nodup_cons, List.forall_mem_cons, List.mem_map]
    rw [Nat.mul_add_div c0, Nat.div_eq_of_lt (Nat.mod_lt _ c0), add_zero]
    generalize x q % (n - q * cell) / cell = j at *
    obtain ⟨h1, h2⟩ := apart c0 e x left (q + 1) (fun i => if i = q + j then entry q else entry i) (by omega) fun i k hi hk g => by
      split_ifs at g
      · omega
      all_goals have := inj _ _ (by omega) (by omega) g; omega
    refine ⟨⟨fun ⟨a, ha, g⟩ => ?_, h1⟩, ⟨_, by omega, by omega, rfl⟩, fun a ha => ?_⟩ <;> obtain ⟨i, i1, i2, i3⟩ := h2 a ha <;> split_ifs at i3
    · have := inj _ _ (by omega) (by omega) (g.symm.trans i3); omega
    · have := inj _ _ (by omega) (by omega) (g.symm.trans i3); omega
    · exact ⟨q, by omega, by omega, i3⟩
    · exact ⟨i, by omega, i2, i3⟩
end Cells

variable {n cell t : ℕ}
theorem cellPlaces_lt (c0 : 0 < cell) (dvd : cell ∣ n) (ht : t ≤ n / cell) (x : ℕ → ℕ) : ∀ a ∈ cellPlaces n cell t x, a < n := fun a ha => by
  obtain ⟨i, -, h, e⟩ := (Cells.apart c0 (Nat.div_mul_cancel dvd).symm x t 0 id (by omega) fun _ _ _ _ => id).2 a ha
  exact Nat.lt_of_div_lt_div (e.trans_lt h)
/-- All positions lie in a set of at most c with the chance of free positions. -/
theorem cells_law {counts : List ℕ} (l : ℕ) (fit : t ≤ counts.getD l 0) (c0 : 0 < cell) (dvd : cell ∣ n) (ht : t ≤ n / cell) (hn : n ≤ 2 ^ 60)
    (G : Finset ℕ) {c : ℕ} (hc : #G ≤ c) : Pr counts (fun raw => ∀ a ∈ cellPlaces n cell t (raw l), a ∈ G) ≤ up (slack * (c / n) ^ t) := by
  refine law_mean l (fun x => ∀ a ∈ cellPlaces n cell t x, a ∈ G) _ ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' fit
  have e := (Nat.div_mul_cancel dvd).symm
  rw [hr]
  refine (Cells.law rfl hn c0 (· ∈ G) r t (n / cell) 0 id ht (by rwa [zero_add])).trans ?_
  have h1 := NNRat.coe_le_coe.2 (pow_le_slack (k := t) le_rfl (ht.trans ((Nat.div_le_self _ _).trans hn)))
  simp only [zero_add, id]
  rw [← sum_div, ← Cells.sum_cells fun i o => ind (cell * i + o ∈ G), div_div, ← Nat.cast_mul, mul_comm cell, ← e]
  simp only [Nat.div_add_mod]
  rw [sum_ind]
  push_cast at h1
  rw [NNRat.coe_mul, NNRat.coe_pow, NNRat.coe_div, NNRat.coe_natCast, NNRat.coe_natCast]
  have h0 := div_nonneg (Nat.cast_nonneg (α := ℚ) #{a ∈ range n | a ∈ G}) (Nat.cast_nonneg n)
  exact mul_le_mul h1 (pow_le_pow_left₀ h0 (div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun a h => (mem_filter.1 h).2).trans hc)) (Nat.cast_nonneg n)) t)
    (pow_nonneg h0 t) (NNRat.coe_nonneg _)
end KL
