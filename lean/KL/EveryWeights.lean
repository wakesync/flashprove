-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryWeights.lean: the levels of chunks, and bounds on a row's sums and output. -/
import KL.Every
import KL.SoftFill
namespace KL.Every
open Finset Spec Ten
open Ints hiding gap weighed mix averaged headFields weighed_range attend_le weight
variable {A : Soft} {J : Join} {n t j r : ℕ} {S U : ℕ → ℤ} {σ most peak : ℤ}
theorem octave_pos (A : Soft) : 0 < A.octave := by unfold Soft.octave; cases A.cells; exacts [one_pos, two_pow_pos _]
theorem weight_le (h : ∀ x ∈ J.weights, 0 ≤ x ∧ x ≤ 2 ^ J.live) (e) : 0 ≤ J.weight e ∧ J.weight e ≤ 2 ^ J.live := by
  rw [Join.weight, List.getD_eq_getElem?_getD]; cases u : J.weights[e]?; exacts [⟨le_rfl, (two_pow_pos _).le⟩, h _ (List.mem_of_getElem? u)]
theorem upTo_is (hn : 0 < n) (hj : j ≤ t / n) : r ≤ upTo n t j ↔ r < n ∧ n * j + r ≤ t := by
  have := (Nat.mul_le_mul_left n hj).trans (Nat.mul_div_le t n); unfold upTo; omega
/-- A key lies in one chunk. -/
theorem chunk_of (hn : 0 < n) (hr : r ≤ t) : r / n ≤ t / n ∧ r % n ≤ upTo n t (r / n) := have a := Nat.div_le_div_right hr
  ⟨a, (upTo_is hn a).2 ⟨Nat.mod_lt _ hn, by rwa [Nat.div_add_mod]⟩⟩
theorem level_is (A : Soft) (S : ℕ → ℤ) (hn : 0 < n) (hj : j ≤ t / n) : (∀ r ≤ upTo n t j, S (n * j + r) ≤ level A n t S j) ∧ level A n t S j ≤ largest S t ∧
    (∃ r ≤ upTo n t j, level A n t S j - S (n * j + r) ≤ A.octave ∧ drop A n t S j * A.octave ≤ largest S t - S (n * j + r)) ∧ (0 < drop A n t S j → ∀ r ≤ upTo n t j, S (n * j + r) < level A n t S j) := by
  have f := first_is (S <| n * j + ·) (upTo n t j); have p := octave_pos A
  have a : top n t S j ≤ largest S t := (first_is S t).2.1 _ ((upTo_is hn hj).1 f.1).2
  have b (r) (m : r ≤ upTo n t j) : S (n * j + r) ≤ top n t S j := f.2.1 r m
  have c : top n t S j = S (n * j + Ints.first (S <| n * j + ·) (upTo n t j)) := rfl
  have d := Int.mul_ediv_add_emod (largest S t - top n t S j - 1) A.octave; have := Int.emod_nonneg (largest S t - top n t S j - 1) p.ne'; have := Int.emod_lt_of_pos (largest S t - top n t S j - 1) p
  have k : 0 ≤ drop A n t S j * A.octave ∧ top n t S j ≤ level A n t S j ∧ level A n t S j - top n t S j ≤ A.octave ∧ (0 < drop A n t S j → top n t S j < level A n t S j) := by
    unfold level drop
    rcases a.eq_or_lt with u | u
    · rw [Int.toNat_of_nonpos (Int.ediv_neg_of_neg_of_pos (by omega) p).le]; simp; omega
    · have q := Int.ediv_nonneg (show 0 ≤ largest S t - top n t S j - 1 by omega) p.le
      have := mul_nonneg q p.le
      rw [Int.toNat_of_nonneg q]; rw [mul_comm] at d; omega
  exact ⟨fun r m => (b r m).trans k.2.1, by unfold level; omega, ⟨_, f.1, c ▸ ⟨k.2.2.1, by unfold level at k; omega⟩⟩, fun u r m => (b r m).trans_lt (k.2.2.2 u)⟩
/-- A key at the row's top lies at its chunk's level. -/
theorem level_top (A : Soft) (hn : 0 < n) (hj : j ≤ t / n) (hr : r ≤ upTo n t j) : level A n t S j - S (n * j + r) = 0 ↔ largest S t - S (n * j + r) = 0 := by
  obtain ⟨a, b, -, d⟩ := level_is A S hn hj; have := a r hr
  refine ⟨fun h => ?_, by omega⟩
  rcases (drop A n t S j).eq_zero_or_pos with u | u
  exacts [by rw [level, u] at h; simpa using h, by have := d u r hr; omega]
theorem sum_chunks (hn : 0 < n) (f : ℕ → ℤ) : ∑ j ∈ range (t / n + 1), ∑ r ∈ range (upTo n t j + 1), f (n * j + r) = ∑ r ∈ range (t + 1), f r := by
  rw [sum_sigma']
  refine sum_nbij' (fun x => n * x.1 + x.2) (fun r => ⟨r / n, r % n⟩) ?_ ?_ ?_ (fun r _ => Nat.div_add_mod ..) (fun _ _ => rfl) <;> simp only [mem_sigma, mem_range, Nat.lt_succ_iff]
  · exact fun x m => ((upTo_is hn m.1).1 m.2).2
  · exact fun r m => chunk_of hn m
  · rintro ⟨j, r⟩ m; have := ((upTo_is hn m.1).1 m.2).1
    simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt this, Nat.mul_add_mod, Nat.mod_eq_of_lt this, add_zero]
variable [Reach] (ok : A.ok) (full : A.full most) (hn : 0 < n)
include ok full hn
theorem part_le (hj : j ≤ t / n) : (0 ≤ part A n t S (fun _ => 1) j ∧ part A n t S (fun _ => 1) j ≤ n * most) ∧ ((∀ r ≤ t, |U r| ≤ peak) → |part A n t S U j| ≤ part A n t S (fun _ => 1) j * peak) := by
  have p (r) (m : r ∈ range (upTo n t j + 1)) := (Soft.weight_range ok full (sub_nonneg.2 ((level_is A S hn hj).1 r (Nat.lt_succ_iff.1 (mem_range.1 m))))).1
  have := ((upTo_is hn hj).1 le_rfl).1; have := p 0 (by simp)
  simp only [part, mul_one, sum_mul]
  exact ⟨⟨sum_nonneg fun r m => (p r m).1, (sum_le_card_nsmul _ _ _ fun r m => (p r m).2).trans (by rw [card_range, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by omega) (by omega))⟩,
    fun h => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r m => abs_mul_le (abs_of_nonneg (p r m).1).le (h _ ((upTo_is hn hj).1 (Nat.lt_succ_iff.1 (mem_range.1 m))).2))⟩
theorem joined_le (h0 : J.weight 0 = 2 ^ J.live) (hJ : ∀ x ∈ J.weights, 0 ≤ x ∧ x ≤ 2 ^ J.live) : (2 ^ J.live * A.least ≤ joined A J n t S (fun _ => 1) ∧ joined A J n t S (fun _ => 1) ≤ (t / n + 1 : ℕ) * (2 ^ J.live * (n * most))) ∧
    ((∀ r ≤ t, |U r| ≤ peak) → |joined A J n t S U| ≤ joined A J n t S (fun _ => 1) * peak) := by
  have p (j) (m : j ∈ range (t / n + 1)) := part_le ok full hn (S := S) (U := U) (peak := peak) (Nat.lt_succ_iff.1 (mem_range.1 m))
  have g (j) := weight_le hJ (drop A n t S j)
  have f := first_is S t; have c := chunk_of hn f.1; have z : largest S t - S (n * (Ints.first S t / n) + Ints.first S t % n) = 0 := by rw [Nat.div_add_mod]; exact sub_self _
  have l := level_is A S hn c.1; have z' := (level_top A hn c.1 c.2).2 z
  have d : drop A n t S (Ints.first S t / n) = 0 := by by_contra u; have := l.2.2.2 (by omega) _ c.2; omega
  refine ⟨⟨le_trans ?_ (single_le_sum (fun j m => mul_nonneg (g j).1 (p j m).1.1) (mem_range.2 (Nat.lt_succ_of_le c.1))),
    (sum_le_card_nsmul _ _ _ fun j m => mul_le_mul (g j).2 (p j m).1.2 (p j m).1.1 (two_pow_pos _).le).trans_eq (by rw [card_range, nsmul_eq_mul])⟩, fun h => ?_⟩
  · rw [d, h0]
    refine mul_le_mul_of_nonneg_left ?_ (two_pow_pos _).le
    simp only [part, mul_one]
    exact ((Soft.weight_range ok full z'.ge).2 z').ge.trans (single_le_sum (f := fun r => A.weight (level A n t S _ - S (n * _ + r))) (fun r m => (Soft.weight_range ok full (sub_nonneg.2 (l.1 r (Nat.lt_succ_iff.1 (mem_range.1 m))))).1.1) (mem_range.2 (Nat.lt_succ_of_le c.2)))
  · rw [joined, joined, sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j m => by rw [mul_assoc]; exact abs_mul_le (abs_of_nonneg (g j).1).le ((p j m).2 h))
end KL.Every
