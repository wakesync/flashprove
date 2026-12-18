-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Arrays that are laid into larger ones. -/
import Direct.IndexSums
namespace Readable
open Finset
variable {R α : Type} [CommRing R]
theorem sum_hit {l : List α} {f : α → R} {n} (h : n < l.length) (others : ∀ m (hm : m < l.length), m ≠ n → f l[m] = 0) :
    (l.map f).sum = f l[n] := by
  rw [← Fin.sum_univ_fun_getElem, sum_eq_single (⟨n, h⟩ : Fin _) (fun m _ ne => others m m.2 (Fin.val_ne_of_ne ne)) (by simp)]
theorem sum_filter_map (l : List α) (p : α → Bool) (f : α → R) : ((l.filter p).map f).sum =
    (l.map fun x => if p x then f x else 0).sum := by
  induction l with | nil => rfl | cons a l ih => rw [List.filter_cons]; split <;> simp [*]
variable {first rows columns pitch i r j : ℕ} (le : columns ≤ pitch) (f : ℕ → ℕ → R)
include le
theorem box_in (hr : r < rows) (hj : j < columns) :
    ∑ a ∈ range rows, ∑ b ∈ range columns, (if first + pitch * r + j = first + pitch * a + b then 1 else 0) * f a b = f r j := by
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b m => by
    rw [if_congr (Q := r = a ∧ j = b) (by rw [← KL.digit_eq (hj.trans_le le) ((mem_range.1 m).trans_le le)]; omega) rfl rfl]]
  simp [ite_and, hr, hj]
theorem box_out (h : i < first ∨ first + rows * pitch ≤ i) :
    ∑ a ∈ range rows, ∑ b ∈ range columns, (if i = first + pitch * a + b then 1 else 0) * f a b = 0 :=
  sum_eq_zero fun a u => sum_eq_zero fun b m => by
    have := KL.Run.below (mem_range.1 u) ((mem_range.1 m).trans_le le); rw [if_neg (by omega), zero_mul]
omit le
theorem box_in' (hr : r < rows) (hj : j < columns) :
    ∑ a ∈ range rows, ∑ b ∈ range columns, (if columns * r + j = columns * a + b then 1 else 0) * f a b = f r j := by
  simpa using box_in (first := 0) le_rfl f hr hj
theorem rows_at (row column) : ∑ a ∈ range rows, ∑ b ∈ range columns, (if row = first + a then 1 else 0) * (if column =
    b then 1 else 0) * f a b =
    if (first ≤ row ∧ row < first + rows) ∧ column < columns then f (row - first) column else 0 := by
  split
  · rename_i h; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.1.1; simp [h.2, show d < rows by omega]
  · refine sum_eq_zero fun a u => sum_eq_zero fun b m => ?_
    have := mem_range.1 u; have := mem_range.1 m; split_ifs <;> first | omega | simp
theorem starts_at : ∀ (l : List ℕ) (first n) (h : n < (starts l first).length), (starts l first)[n] = first + (l.take n).sum
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => by simp
  | _ :: l, _, n + 1, h => by simp [starts_at l, add_assoc]
theorem sums_mono (l : List ℕ) {m n} (h : m < n) (hm : m < l.length) : (l.take m).sum + l[m] ≤ (l.take n).sum :=
  List.sum_take_succ l m hm ▸ List.monotone_sum_take l h
theorem sums_le (l : List ℕ) {m} (hm : m < l.length) : (l.take m).sum + l[m] ≤ l.sum := by simpa using sums_mono l hm hm
theorem part_hit {L : List (Placement × α)} {width : α → ℕ} (x : α → ℕ → ℕ → R)
    (apart : L.Pairwise fun a b => a.1.part = b.1.part → a.1.first + a.1.rows * a.1.pitch ≤ b.1.first) (le : ∀ q ∈ L,
      width q.2 ≤ q.1.pitch)
    {n} (h : n < L.length) (hr : r < L[n].1.rows) (hj : j < width L[n].2) :
    ((L.filter (·.1.part = L[n].1.part)).map fun q => ∑ a ∈ range q.1.rows, ∑ b ∈ range (width q.2),
      (if L[n].1.first + L[n].1.pitch * r + j = q.1.first + q.1.pitch * a + b then 1 else 0) * x q.2 a b).sum = x L[n].2 r j := by
  refine (sum_filter_map ..).trans ((sum_hit h fun m hm ne => ite_eq_right_iff.2 fun e =>
    box_out (le _ (List.getElem_mem _)) _ ?_).trans
    ((if_pos (by simp)).trans (box_in (le _ (List.getElem_mem _)) _ hr hj)))
  have := KL.Run.below hr (hj.trans_le (le _ (List.getElem_mem _)))
  rcases ne.lt_or_gt with lt | lt <;>
    have := List.pairwise_iff_getElem.1 apart _ _ ‹_› ‹_› lt (by simpa [eq_comm] using e) <;> omega
theorem runs_hit {parts : List (ℕ × ℕ)} {P : List α} (x : α → ℕ → R) {p} (h : p < parts.length) (h' : p < P.length)
    (hi : i < parts[p].1 * parts[p].2) : ((P.zip (parts.zip (starts (parts.map (·.1))))).map fun q => ∑ a ∈ range q.2.1.1,
      ∑ b ∈ range q.2.1.2,
      (if ((parts.map (·.1)).take p).sum + i / parts[p].2 = q.2.2 + a then 1 else 0) * (if i % parts[p].2 = b then 1 else 0) *
        x q.1 (q.2.1.2 * a + b)).sum = x P[p] i := by
  have lt : i / parts[p].2 < parts[p].1 := Nat.div_lt_of_lt_mul (mul_comm parts[p].1 _ ▸ hi)
  have lt' := Nat.mod_lt i (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi))
  have := Nat.zero_le (i / parts[p].2)
  rw [sum_hit (n := p) (by simp [h, h']) fun m hm ne => ?_] <;> simp only [List.getElem_zip, starts_at, rows_at, zero_add]
  · rw [if_pos (by omega), Nat.add_sub_cancel_left, Nat.div_add_mod]
  simp only [List.length_zip, lt_min_iff] at hm
  rcases ne.lt_or_gt with u | u <;> have := sums_mono (parts.map (·.1)) u (by simp [*]) <;> rw [List.getElem_map] at this <;>
    exact if_neg (by omega)
theorem rows_hit {L : List α} {first rows : α → ℕ} {c run card row n} (x : α → ℕ → ℕ → ℕ → R) (e : L.map first =
    starts (L.map (c * rows ·)))
    (h : n < L.length) (hc : card < c) (hj : j < run) (hr : row < c * rows L[n]) :
    first L[n] + c * (row % rows L[n]) + row / rows L[n] < c * (L.map rows).sum ∧
    (L.map fun q => ∑ y ∈ range c, ∑ b ∈ range run, ∑ k ∈ range c, ∑ a ∈ range (rows q), (if run * card + j = run * y +
      b then 1 else 0) *
      (if first L[n] + c * (row % rows L[n]) + row / rows L[n] = first q + c * a + k then 1 else 0) * x q y (rows q * k +
        a) b).sum =
      x L[n] card row j := by
  have lt : row / rows L[n] < c := Nat.div_lt_of_lt_mul (mul_comm c _ ▸ hr)
  have lt' := Nat.mod_lt row (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hr))
  have low := KL.Run.below lt' lt
  have at' m (hm : m < L.length) : first L[m] = ((L.map (c * rows ·)).take m).sum := by
    have := List.getElem_of_eq e (i := m) (by simpa); rwa [List.getElem_map, starts_at, zero_add] at this
  simp only [mul_assoc, ← mul_sum, box_in' _ hc hj, sum_comm (s := range c)]
  refine ⟨?_, ?_⟩
  · have := sums_le (L.map (c * rows ·)) (m := n) (by simpa)
    rw [List.getElem_map, List.sum_map_mul_left, ← at' n h, mul_comm c (rows _)] at this; omega
  have := Nat.zero_le (row / rows L[n])
  refine (sum_hit h fun m hm ne => box_out le_rfl _ ?_).trans (by rw [box_in le_rfl _ lt' lt, Nat.div_add_mod])
  rcases ne.lt_or_gt with u | u <;> have := sums_mono (L.map (c * rows ·)) u (by simpa) <;>
    rw [List.getElem_map, ← at' n h, ← at' m hm, mul_comm c] at this <;> omega
end Readable
