-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The coins of vacancies. -/
import Prover.MixedVacancies
import Direct.Batching
import Direct.HonestSets
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open Finset
variable [Setting] {s : State} {n : ℕ}
local notation "c" => cardCount
theorem wp_eqCoins_form {J : Type} {Q} (k : J → F) (a : J → ℕ → F) (h : ∀ (W : ArrV) r u o, W.shape = [n] →
    ((∀ j, k j + ∑ i ∈ range n, W [i] * a j i = 0) → ∀ j z, z.length = log2 n → k j + ∑ i ∈ range n, eqF z i * a j i = 0) → Q (W, r) (s.at u o)) :
    wp (eqCoins.V n 64) s Q := by
  refine wp_ite (fun _ => wp_bind (wp_coinArray k a fun W u o e on => wp_pure (h _ _ u o e fun z j _ _ => ?_))) fun many =>
    wp_bind (wp_point_form _ (fun j => multilinear_eq n (k j) (a j)) fun r u o _ _ on => wp_bind (wp_eqArray_if fun W e w => wp_pure
      (h _ _ u o e fun z => on fun j => (congrArg _ (sum_congr rfl fun i m => ?_)).trans (z j))))
  · rw [(on z j).1, sum_eq_zero fun i m => by rw [(on z j).2 i (mem_range.1 m), mul_zero], add_zero]
  · rw [w i (mem_range.1 m), if_neg (by omega), eqAtV_eqF]
theorem wp_eqCoins_shape [Judge] {Q} (h : ∀ (W : ArrV) r u o, W.shape = [n] → Q (W, r) (s.at u o)) : wp (eqCoins.V n 64) s Q :=
  wp_ite (fun _ => wp_bind (wp_bind (wp_coins_all fun _ u o _ _ => wp_pure (wp_pure (h _ _ u o rfl))))) fun _ =>
    wp_bind (wp_point_all fun _ u o _ _ => wp_bind (wp_eqArray_if fun _ e _ => wp_pure (h _ _ u o e)))
def Fold.Sized (size : ℕ × ℕ) (y : Fold) : Prop := y.2.1.shape = [size.1] ∧ y.2.2.shape = [size.2]
def drawFold (size : ℕ × ℕ) : V Fold := do pure (← coinsByCard.V [], (← eqCoins.V size.1 64).1, (← eqCoins.V size.2 64).1)
omit [Setting] in
theorem exists_cell {a rows columns} (h : n < a * rows * columns) : ∃ card < a, ∃ i < rows, ∃ j < columns, columns * (rows * card + i) + j = n :=
  have u := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ h)
  ⟨_, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ u), _, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt u)), _,
    Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)), by rw [Nat.div_add_mod, Nat.div_add_mod]⟩
theorem Fold.Sized.zero {size} {y : Fold} (h : y.Sized size) {x} (z : ∀ n < c * size.1 * size.2, x n = 0) : y.of x = 0 := by
  simp only [Fold.of, Arr.size.V, h.1, h.2, List.prod_singleton]
  iterate 3 refine sum_eq_zero fun _ _ => ?_
  rw [z _ (below (below (mem_range.1 ‹_›) (mem_range.1 ‹_›)) (mem_range.1 ‹_›)), mul_zero]
theorem wp_drawFold {size} (S : F) (x : ℕ → F) : wp (drawFold size) s fun y s' => (∃ u o, s' = s.at u o) ∧ y.Sized size ∧
    (S + y.of x = 0 → S = 0 ∧ ∀ n < c * size.1 * size.2, x n = 0) := by
  obtain ⟨rows, columns⟩ := size
  let Z n := {z : List F // z.length = log2 n}
  refine wp_bind (wp_bind (wp_pure (wp_coinArray (J := Z rows × Z columns) (fun _ => S) (fun z card => ∑ i ∈ range rows, eqF z.1 i *
    ∑ j ∈ range columns, eqF z.2 j * x (columns * (rows * card + i) + j)) fun A _ _ _ a => ?_)))
  refine wp_bind (wp_eqCoins_form (J := Z columns) (fun _ => S) (fun z i => ∑ card ∈ range c, A [card] *
    ∑ j ∈ range columns, eqF z j * x (columns * (rows * card + i) + j)) fun B _ _ _ p b => ?_)
  refine wp_bind (wp_eqCoins_form (J := Unit) (fun _ => S) (fun _ j => ∑ card ∈ range c, ∑ i ∈ range rows,
    A [card] * B [i] * x (columns * (rows * card + i) + j)) fun C _ u o q d => wp_pure ⟨⟨u, o, rfl⟩, ⟨p, q⟩, fun e => ?_⟩)
  have all := a fun z => by
    refine (congrArg _ ?_).trans (b (fun y => (congrArg _ ?_).trans (d (fun _ => (congrArg _ ?_).trans e) () y y.2)) z.2 z.1 z.1.2)
    · simp only [mul_sum]; rw [sum_comm]; iterate 3 refine sum_congr rfl fun _ _ => ?_
      ring
    · simp only [mul_sum]; rw [sum_comm, sum_comm (s := range columns)]; refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm (s := range columns)]; iterate 2 refine sum_congr rfl fun _ _ => ?_
      ring
    · simp only [mul_sum, Fold.of, Arr.size.V, p, q, List.prod_singleton]; rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]; iterate 2 refine sum_congr rfl fun _ _ => ?_
      ring
  refine ⟨(all (⟨cornerOf _ 0, length_corner ..⟩, ⟨cornerOf _ 0, length_corner ..⟩)).1, fun n lt => ?_⟩
  obtain ⟨card, h, i, g, j, k, rfl⟩ := exists_cell lt
  exact ((sum_corner _ (Nat.le_pow_clog one_lt_two _) g).trans (sum_corner _ (Nat.le_pow_clog one_lt_two _) k)).symm.trans
    ((all (⟨cornerOf _ i, length_corner ..⟩, ⟨cornerOf _ j, length_corner ..⟩)).2 card h)
abbrev Folds := ArrV × ArrV × List Fold
def Folds.Sized (sizes : List (ℕ × ℕ)) (y : Folds) : Prop := y.2.1.shape = [sizes.length] ∧ List.Forall₂ Fold.Sized sizes y.2.2
/-- The limbs x(tensor, entry, limb), folded. -/
def Folds.of (y : Folds) (x : ℕ → ℕ → ℕ → F) : F := ∑ k ∈ range y.2.2.length, y.2.1 [k] * y.2.2[k]!.of fun n => limbsUnder y.1 (x k n)
def Naught (sizes : List (ℕ × ℕ)) (x : ℕ → ℕ → ℕ → F) : Prop := ∀ k < sizes.length, ∀ n < c * sizes[k]!.1 * sizes[k]!.2, ∀ l < 4, x k n l = 0
variable {sizes : List (ℕ × ℕ)}
theorem Folds.Sized.zero {y : Folds} (h : y.Sized sizes) {x} (z : Naught sizes x) : y.of x = 0 := sum_eq_zero fun k m => by
  have m := mem_range.1 m; have lt := h.2.length_eq ▸ m
  have := (List.forall₂_iff_get.1 h.2).2 k lt m
  rw [getElem!_pos y.2.2 k m]
  exact mul_eq_zero_of_right _ (this.zero fun n g => sum_eq_zero fun l u => by
    rw [z k lt n (by rwa [getElem!_pos sizes k lt]) l (mem_range.1 u), mul_zero])
theorem Fold.of_mul (y : Fold) (a : F) (x) : y.of (a * x ·) = a * y.of x := by simp only [Fold.of, mul_sum, mul_left_comm a]
/-- **A false claim stays false, and limbs that aren't 0 make it false.** -/
theorem wp_drawFolds (R : F) (x : ℕ → ℕ → ℕ → F) : wp (Format.drawFolds.V sizes) s fun (y : Folds) s' => (∃ u o, s' = s.at u o) ∧ y.Sized sizes ∧
    (R + y.of x = 0 → R = 0 ∧ Naught sizes x) := by
  let J := {q : ℕ × ℕ // q.1 < sizes.length ∧ q.2 < c * sizes[q.1]!.1 * sizes[q.1]!.2}
  refine wp_bind (wp_coinArray (J := J) 0 (fun q => x q.1.1 q.1.2) fun A _ _ _ a => wp_bind (wp_coinArray (J := J) 0
    (fun q k => if k = q.1.1 then limbsUnder A (x k q.1.2) else 0) fun B _ _ p b => ?_))
  refine wp_then (wp_mapM (f := drawFold) (fun l ys s' => (∃ u o, s' = s.at u o) ∧ List.Forall₂ Fold.Sized l ys ∧ (R + Folds.of (A, B, ys) x = 0 → R = 0 ∧
    ∀ k < l.length, ∀ n < c * l[k]!.1 * l[k]!.2, B [k] * limbsUnder A (x k n) = 0)) ⟨⟨_, _, rfl⟩, .nil, by simp [Folds.of]⟩ ?_) ?_
  · rintro l size rest ys _ - ⟨⟨u, o, rfl⟩, g, e⟩
    refine wp_mono (wp_drawFold (R + Folds.of (A, B, ys) x) fun n => B [l.length] * limbsUnder A (x l.length n)) ?_
    rintro y _ ⟨⟨u, o, rfl⟩, k, z⟩
    refine ⟨⟨u, o, rfl⟩, List.rel_append g (.cons k .nil), fun t => ?_⟩
    obtain ⟨t, v⟩ := z (by
      rw [← t, Fold.of_mul, add_assoc, g.length_eq]; simp only [Folds.of, List.length_append, List.length_singleton, sum_range_succ]
      congr 2; exacts [sum_congr rfl fun i m => by simp [List.getElem?_append_left (mem_range.1 m)], by simp])
    refine ⟨(e t).1, fun k lt => ?_⟩
    obtain m | rfl : k < l.length ∨ k = l.length := by simp at lt; omega
    exacts [by simpa [List.getElem?_append_left m] using (e t).2 k m, by simpa using v]
  rintro ys _ ⟨e, g, z⟩
  refine wp_pure ⟨e, ⟨p, g⟩, fun t => ⟨(z t).1, fun k lt n m => (a (fun q => ?_) ⟨(k, n), lt, m⟩).2⟩⟩
  simpa [limbsUnder] using (b (fun q => by simpa [q.2.1] using (z t).2 _ q.2.1 _ q.2.2) q).2 _ q.2.1
theorem wp_drawFolds_all [Judge] : wp (Format.drawFolds.V sizes) s fun (y : Folds) s' => (∃ u o, s' = s.at u o) ∧ y.Sized sizes := by
  refine wp_bind (wp_coinArray_all fun _ _ _ => wp_bind (wp_bind (wp_coins_all fun _ _ _ _ _ => wp_pure (wp_then
    (wp_mapM_each (f := drawFold) (∃ u o, · = s.at u o) Fold.Sized ⟨_, _, rfl⟩ ?_) fun _ _ q => wp_pure ⟨q.2, rfl, q.1⟩))))
  rintro _ - _ ⟨u, o, rfl⟩
  exact wp_bind (wp_bind (wp_pure (wp_coinArray_all fun _ _ _ => wp_bind (wp_eqCoins_shape fun _ _ _ _ a => wp_bind
    (wp_eqCoins_shape fun _ _ _ _ b => wp_pure ⟨⟨a, b⟩, _, _, rfl⟩)))))
end Readable.Direct
