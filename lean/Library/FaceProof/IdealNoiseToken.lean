-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseToken.lean: one position under ideal noise. The mean weight of a word's gap is at most a factor times the probability that the word is the best one, plus a small rest.
-/
import FaceProof.IdealNoiseTail
import FaceProof.IdealNoiseTokenOne
import FaceProof.CountGaps

set_option autoImplicit false

namespace FlashProve.IdealNoise
open Finset

/-- gapUnder, written for one row of logits and one row of numbers. -/
def rowGap (used : ℕ) (unit : ℤ) (bits t : ℕ) (logits : Row) (numbers : ℕ → ℕ) (word : ℕ) : ℤ :=
  largest used fun other =>
    (logits other + unit * (noiseAt bits t (numbers other) : ℕ) + unit * (0 : ℕ)) -
      (logits word + unit * (noiseAt bits t (numbers word) : ℕ) + unit * (0 : ℕ)) + if other < word then 1 else 0

/-- A row of numbers, 0 beyond its end. -/
def readRow {vocabulary : ℕ} (row : Fin vocabulary → Fin (2 ^ 32)) (word : ℕ) : ℕ :=
  if h : word < vocabulary then row ⟨word, h⟩ else 0

theorem largest_shift {used w : ℕ} (hw : w < used) (D : ℕ → ℤ) {x : ℤ} (hx : 0 ≤ x) :
    largest used (fun o => if o = w then 0 else D o - x) = max 0 (largest used (fun o => if o = w then 0 else D o) - x) := by
  have at0 := Count.le_largest (fun o => if o = w then 0 else D o - x) hw
  simp only [if_true] at at0
  apply le_antisymm
  · refine Count.largest_le (by omega) fun o ho => ?_
    by_cases h : o = w
    · simp [h]
    · have := Count.le_largest (fun o => if o = w then 0 else D o) ho
      simp only [if_neg h] at this ⊢
      exact le_max_of_le_right (by linarith)
  · refine max_le at0 ?_
    rw [sub_le_iff_le_add]
    refine Count.largest_le (by omega) fun o ho => ?_
    by_cases h : o = w
    · simp only [if_pos h]
      linarith
    · have := Count.le_largest (fun o => if o = w then 0 else D o - x) ho
      simp only [if_neg h] at this ⊢
      linarith

section
variable {β : Type} [Fintype β] (ν : β → ℕ) (beyond : ℕ) {vocabulary : ℕ}

/-- The noise of a row of any entries, and a fixed value beyond its end. -/
def noiseRow (row : Fin vocabulary → β) (word : ℕ) : ℕ := if h : word < vocabulary then ν (row ⟨word, h⟩) else beyond

/-- rowGap in terms of noiseRow. -/
def gapOf (used : ℕ) (unit : ℤ) (logits : Row) (word : ℕ) (row : Fin vocabulary → β) : ℤ :=
  largest used fun other =>
    (logits other + unit * (noiseRow ν beyond row other : ℕ) + unit * (0 : ℕ)) -
      (logits word + unit * (noiseRow ν beyond row word : ℕ) + unit * (0 : ℕ)) + if other < word then 1 else 0

/-- With the other entries fixed, the gap is a fixed number less the word's own noise, or 0. -/
theorem gapOf_split {used : ℕ} {unit : ℤ} (pos : 0 < unit) (logits : Row) {word : ℕ} (inUse : word < used) (inside : word < vocabulary)
    (rest : {j : Fin vocabulary // j ≠ ⟨word, inside⟩} → β) :
    ∃ G : ℤ, ∀ a : β, gapOf ν beyond used unit logits word ((Equiv.funSplitAt ⟨word, inside⟩ β).symm (a, rest)) =
      max 0 (G - unit * (ν a : ℕ)) := by
  let restNoise (o : ℕ) : ℕ := if h : o < vocabulary then
    (if h2 : (⟨o, h⟩ : Fin vocabulary) = ⟨word, inside⟩ then 0 else ν (rest ⟨⟨o, h⟩, h2⟩)) else beyond
  have read : ∀ a o, noiseRow ν beyond ((Equiv.funSplitAt ⟨word, inside⟩ β).symm (a, rest)) o = if o = word then ν a else restNoise o := by
    intro a o
    unfold noiseRow
    by_cases h : o < vocabulary
    · by_cases h2 : o = word
      · subst h2
        simp [h, Equiv.funSplitAt_symm_apply]
      · have h3 : (⟨o, h⟩ : Fin vocabulary) ≠ ⟨word, inside⟩ := by simpa [Fin.ext_iff] using! h2
        simp [h, h2, h3, restNoise, Equiv.funSplitAt_symm_apply]
    · have h2 : o ≠ word := by omega
      simp [h, h2, restNoise]
  let D (o : ℕ) : ℤ := logits o + unit * (restNoise o : ℕ) - logits word + if o < word then 1 else 0
  refine ⟨largest used fun o => if o = word then 0 else D o, fun a => ?_⟩
  rw [← largest_shift inUse D (by positivity : 0 ≤ unit * ((ν a : ℕ) : ℤ))]
  unfold gapOf
  congr 1
  funext o
  rw [read, read, if_pos rfl]
  by_cases h : o = word
  · subst h
    simp
  · simp only [if_neg h, D]
    ring

theorem token_of_tail (size : (Fintype.card β : ℝ) = 2 ^ 32) {bits t : ℕ} (low : 16 ≤ bits)
    (tail : ∀ (k : ℤ) (g : ℕ), (#{a : β | k - g ≤ (ν a : ℤ)} : ℝ) ≤
      Real.exp (1 / 192 + 1 / (128 * t)) * Real.exp (256 * g / (t * 2 ^ bits)) * (#{a : β | k ≤ (ν a : ℤ)} + 2) + 2)
    {used : ℕ} {unit : ℤ} (pos : 0 < unit) (clip : ℕ) (logits : Row) {word : ℕ} (inUse : word < used) (le : used ≤ vocabulary)
    {tilt s : ℝ} (warm : 256 < tilt * t) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ∑ row : Fin vocabulary → β, weight unit clip (Real.exp (-(tilt / 2 ^ bits))) s (gapOf ν beyond used unit logits word row) ≤
      tokenFactor t tilt * #{row : Fin vocabulary → β | gapOf ν beyond used unit logits word row = 0} +
        tokenRest t (clip / 2 ^ bits) tilt s * (2 ^ 32) ^ vocabulary := by
  have inside : word < vocabulary := by omega
  generalize hr : Real.exp (-(tilt / 2 ^ bits)) = r
  generalize hc : tokenFactor t tilt = c
  generalize hρ : tokenRest t (clip / 2 ^ bits) tilt s = ρ
  have all : ∑ row : Fin vocabulary → β, (weight unit clip r s (gapOf ν beyond used unit logits word row) -
      c * (if gapOf ν beyond used unit logits word row = 0 then 1 else 0) - ρ) ≤ 0 := by
    rw [← Equiv.sum_comp (Equiv.funSplitAt ⟨word, inside⟩ β).symm, Fintype.sum_prod_type_right]
    refine sum_nonpos fun rest _ => ?_
    obtain ⟨G, hG⟩ := gapOf_split ν beyond pos logits inUse inside rest
    simp only [hG]
    have one := one_number size ν low tail pos clip warm s0 s1 G
    rw [hr, hc, hρ] at one
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul, size]
    linarith
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, size] at all
  linarith

end

theorem token {bits t used vocabulary : ℕ} (low : 16 ≤ bits) (high : bits ≤ 48) {unit : ℤ} (pos : 0 < unit) (clip : ℕ)
    (logits : Row) {word : ℕ} (inUse : word < used) (le : used ≤ vocabulary) {tilt s : ℝ} (warm : 256 < tilt * t)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ∑ row : Fin vocabulary → Fin (2 ^ 32),
        weight unit clip (Real.exp (-(tilt / 2 ^ bits))) s (rowGap used unit bits t logits (readRow row) word) ≤
      tokenFactor t tilt * #{row : Fin vocabulary → Fin (2 ^ 32) | rowGap used unit bits t logits (readRow row) word = 0} +
        tokenRest t (clip / 2 ^ bits) tilt s * (2 ^ 32) ^ vocabulary := by
  have t1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · norm_num at warm
    · exact h
  have size : (Fintype.card (Fin (2 ^ 32)) : ℝ) = 2 ^ 32 := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have same : ∀ row : Fin vocabulary → Fin (2 ^ 32), rowGap used unit bits t logits (readRow row) word =
      gapOf (fun a : Fin (2 ^ 32) => noiseAt bits t a) (noiseAt bits t 0) used unit logits word row := by
    intro row
    have read : ∀ o, noiseAt bits t (readRow row o) = noiseRow (fun a : Fin (2 ^ 32) => noiseAt bits t a) (noiseAt bits t 0) row o := by
      intro o
      unfold readRow noiseRow
      split <;> rfl
    unfold rowGap gapOf
    simp only [read]
  simp only [same]
  exact token_of_tail _ _ size low (tail low high t1) pos clip logits inUse le warm s0 s1

end FlashProve.IdealNoise
