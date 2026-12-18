-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseMean.lean: means over the ideal source. Functions of distinct positions multiply, and the bound for one position is read at the source.
-/
import FaceProof.IdealNoiseToken

set_option autoImplicit false

namespace FlashProve.IdealNoise
open Finset

variable {positions vocabulary : ℕ}

theorem gapUnder_withNoise (numbers : ReleasedNumbers) (model : LanguageModel) (source : ℕ → ℕ → ℕ) (t : ℕ) (text : List ℕ) (word : ℕ) :
    gapUnder numbers (model.withNoise numbers.noiseBits source t) none text word =
      rowGap model.usedVocabulary model.logitUnit numbers.noiseBits t (model.logits text (text.length - 1)) (source (text.length - 1)) word := rfl

/-- A source of idealMean, read at all positions and words. -/
def readSource (source : Fin positions → Fin vocabulary → Fin (2 ^ 32)) (position word : ℕ) : ℕ :=
  if h : position < positions ∧ word < vocabulary then source ⟨position, h.1⟩ ⟨word, h.2⟩ else 0

theorem idealMean_eq (f : (ℕ → ℕ → ℕ) → ℝ) : idealMean positions vocabulary f =
    (∑ source : Fin positions → Fin vocabulary → Fin (2 ^ 32), f (readSource source)) / (2 ^ 32) ^ (positions * vocabulary) := rfl

theorem readSource_row (source : Fin positions → Fin vocabulary → Fin (2 ^ 32)) (p : Fin positions) :
    readSource source p = readRow (source p) := by
  funext word
  unfold readSource readRow
  by_cases h : word < vocabulary
  · rw [dif_pos ⟨p.isLt, h⟩, dif_pos h]
  · rw [dif_neg (fun both => h both.2), dif_neg h]

theorem card_rows : (Fintype.card (Fin vocabulary → Fin (2 ^ 32)) : ℝ) = (2 ^ 32) ^ vocabulary := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

theorem card_sources : (Fintype.card (Fin positions → Fin vocabulary → Fin (2 ^ 32)) : ℝ) = (2 ^ 32) ^ (positions * vocabulary) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, card_rows, ← pow_mul, mul_comm]

theorem idealMean_mono {f g : (ℕ → ℕ → ℕ) → ℝ} (h : ∀ source, f source ≤ g source) :
    idealMean positions vocabulary f ≤ idealMean positions vocabulary g := by
  rw [idealMean_eq, idealMean_eq]
  exact div_le_div_of_nonneg_right (sum_le_sum fun source _ => h _) (by positivity)

theorem idealMean_const (c : ℝ) : idealMean positions vocabulary (fun _ => c) = c := by
  rw [idealMean_eq, sum_const, card_univ, nsmul_eq_mul, card_sources]
  field_simp

theorem idealMean_const_mul (c : ℝ) (f : (ℕ → ℕ → ℕ) → ℝ) :
    idealMean positions vocabulary (fun source => c * f source) = c * idealMean positions vocabulary f := by
  rw [idealMean_eq, idealMean_eq, ← mul_sum, mul_div_assoc]

theorem idealMean_sum {ι : Type} (s : Finset ι) (f : ι → (ℕ → ℕ → ℕ) → ℝ) :
    idealMean positions vocabulary (fun source => ∑ i ∈ s, f i source) = ∑ i ∈ s, idealMean positions vocabulary (f i) := by
  simp only [idealMean_eq]
  rw [sum_comm, sum_div]

/-- The mean of a function of one row. -/
noncomputable def rowMean (vocabulary : ℕ) (F : (ℕ → ℕ) → ℝ) : ℝ :=
  (∑ row : Fin vocabulary → Fin (2 ^ 32), F (readRow row)) / (2 ^ 32) ^ vocabulary

theorem rowMean_one : rowMean vocabulary (fun _ => 1) = 1 := by
  rw [rowMean, sum_const, card_univ, nsmul_eq_mul, card_rows]
  field_simp

/-- The rows of a source are independent. -/
theorem idealMean_all (g : ℕ → (ℕ → ℕ) → ℝ) :
    idealMean positions vocabulary (fun source => ∏ p ∈ range positions, g p (source p)) =
      ∏ p ∈ range positions, rowMean vocabulary (g p) := by
  rw [idealMean_eq]
  have each : ∀ source : Fin positions → Fin vocabulary → Fin (2 ^ 32),
      ∏ p ∈ range positions, g p (readSource source p) = ∏ p : Fin positions, g p (readRow (source p)) := fun source => by
    rw [← Fin.prod_univ_eq_prod_range (fun p => g p (readSource source p))]
    exact prod_congr rfl fun p _ => by rw [readSource_row]
  simp only [each]
  rw [← Fin.prod_univ_eq_prod_range (fun p => rowMean vocabulary (g p))]
  simp only [rowMean]
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, Finset.prod_univ_sum, Fintype.piFinset_univ,
    mul_comm positions, pow_mul ((2 : ℝ) ^ 32)]

theorem reindex {n : ℕ} (start : ℕ) (room : start + n ≤ positions) (h : ℕ → ℝ) :
    ∏ q ∈ range positions, (if start ≤ q ∧ q < start + n then h (q - start) else 1) = ∏ i ∈ range n, h i := by
  rw [← prod_filter]
  have same : (range positions).filter (fun q => start ≤ q ∧ q < start + n) = Ico start (start + n) := by
    ext q; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [same, prod_Ico_eq_prod_range]
  simp

theorem idealMean_row {p : ℕ} (h : p < positions) (F : (ℕ → ℕ) → ℝ) :
    idealMean positions vocabulary (fun source => F (source p)) =
      (∑ row : Fin vocabulary → Fin (2 ^ 32), F (readRow row)) / (2 ^ 32) ^ vocabulary := by
  have all := idealMean_all (positions := positions) (vocabulary := vocabulary) (fun q row => if q = p then F row else 1)
  have left : ∀ source : ℕ → ℕ → ℕ, ∏ q ∈ range positions, (if q = p then F (source q) else 1) = F (source p) := fun source => by
    rw [prod_ite_eq' (range positions) p (fun q => F (source q)), if_pos (mem_range.2 h)]
  have right : ∀ q, rowMean vocabulary (fun row => if q = p then F row else 1) = if q = p then rowMean vocabulary F else 1 := fun q => by
    split
    · rfl
    · exact rowMean_one
  simp only [left, right] at all
  rw [all, prod_ite_eq' (range positions) p (fun _ => rowMean vocabulary F), if_pos (mem_range.2 h)]
  rfl

/-- Functions of the rows at distinct positions are independent. -/
theorem idealMean_prod {n : ℕ} (start : ℕ) (room : start + n ≤ positions) (F : ℕ → (ℕ → ℕ) → ℝ) :
    idealMean positions vocabulary (fun source => ∏ i ∈ range n, F i (source (start + i))) =
      ∏ i ∈ range n, idealMean positions vocabulary (fun source => F i (source (start + i))) := by
  have all := idealMean_all (positions := positions) (vocabulary := vocabulary)
    (fun q row => if start ≤ q ∧ q < start + n then F (q - start) row else 1)
  have left : ∀ source : ℕ → ℕ → ℕ, ∏ q ∈ range positions, (if start ≤ q ∧ q < start + n then F (q - start) (source q) else 1) =
      ∏ i ∈ range n, F i (source (start + i)) := fun source => by
    rw [← reindex start room (fun i => F i (source (start + i)))]
    refine prod_congr rfl fun q _ => ?_
    split
    · rename_i c
      rw [Nat.add_sub_cancel' c.1]
    · rfl
  have right : ∀ q, rowMean vocabulary (fun row => if start ≤ q ∧ q < start + n then F (q - start) row else 1) =
      if start ≤ q ∧ q < start + n then rowMean vocabulary (F (q - start)) else 1 := fun q => by
    split
    · rfl
    · exact rowMean_one
  simp only [left, right] at all
  rw [all, reindex start room (fun i => rowMean vocabulary (F i))]
  exact prod_congr rfl fun i hi => (idealMean_row (by have := mem_range.1 hi; omega) (F i)).symm

theorem gapUnder_nonneg (numbers : ReleasedNumbers) (model : LanguageModel) (text : List ℕ) {word : ℕ}
    (inUse : word < model.usedVocabulary) : 0 ≤ gapUnder numbers model none text word := by
  have h := Count.le_largest (fun other => scoresUnder numbers model none text other - scoresUnder numbers model none text word +
    if other < word then 1 else 0) inUse
  simpa using! h

/-- Among the words in use the gap is 0 exactly at the sampled word. -/
theorem gapUnder_eq_zero_iff (numbers : ReleasedNumbers) (model : LanguageModel) (text : List ℕ) {word : ℕ}
    (inUse : word < model.usedVocabulary) :
    gapUnder numbers model none text word = 0 ↔ firstMaximum model.usedVocabulary (scoresUnder numbers model none text) = word := by
  obtain ⟨m1, m2, m3⟩ := Count.firstMaximum_spec model.usedVocabulary (scoresUnder numbers model none text)
  have small := m1 (by omega)
  constructor
  · intro zero
    have lead : ∀ other < model.usedVocabulary, scoresUnder numbers model none text other - scoresUnder numbers model none text word +
        (if other < word then 1 else 0) ≤ 0 := fun other h => by
      exact (Count.le_largest (fun other => scoresUnder numbers model none text other - scoresUnder numbers model none text word +
        if other < word then 1 else 0) h).trans zero.le
    rcases lt_trichotomy (firstMaximum model.usedVocabulary (scoresUnder numbers model none text)) word with h | h | h
    · have a := lead _ small
      rw [if_pos h] at a
      have b := m2 word inUse
      omega
    · exact h
    · have a := lead _ small
      have b := m3 word h
      split at a <;> omega
  · rintro rfl
    refine le_antisymm (Count.largest_le (by omega) fun other h => ?_) (gapUnder_nonneg numbers model text inUse)
    have a := m2 other h
    split
    · rename_i before
      have b := m3 other before
      omega
    · omega

/-- The bound for one position, at the source. -/
theorem mean_weight (numbers : ReleasedNumbers) (low : 16 ≤ numbers.noiseBits) (high : numbers.noiseBits ≤ 48) (clip : ℕ)
    (model : LanguageModel) (unit : 0 < model.logitUnit) (used : model.usedVocabulary ≤ vocabulary)
    (text : List ℕ) (room : text.length - 1 < positions) {word : ℕ} (inUse : word < model.usedVocabulary)
    {t : ℕ} {tilt s : ℝ} (warm : 256 < tilt * t) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    idealMean positions vocabulary (fun source => weight model.logitUnit clip (Real.exp (-(tilt / 2 ^ numbers.noiseBits))) s
        (gapUnder numbers (model.withNoise numbers.noiseBits source t) none text word)) ≤
      tokenFactor t tilt * idealSampled positions vocabulary numbers model t text word +
        tokenRest t (clip / 2 ^ numbers.noiseBits) tilt s := by
  classical
  have sampled : idealSampled positions vocabulary numbers model t text word =
      (#{row : Fin vocabulary → Fin (2 ^ 32) | rowGap model.usedVocabulary model.logitUnit numbers.noiseBits t
        (model.logits text (text.length - 1)) (readRow row) word = 0} : ℝ) / (2 ^ 32) ^ vocabulary := by
    have e : idealSampled positions vocabulary numbers model t text word = idealMean positions vocabulary (fun source =>
        (fun row : ℕ → ℕ => if rowGap model.usedVocabulary model.logitUnit numbers.noiseBits t
          (model.logits text (text.length - 1)) row word = 0 then (1 : ℝ) else 0) (source (text.length - 1))) := by
      unfold idealSampled idealProbability
      congr 1
      funext source
      have iff : rowGap model.usedVocabulary model.logitUnit numbers.noiseBits t
          (model.logits text (text.length - 1)) (source (text.length - 1)) word = 0 ↔
          firstMaximum model.usedVocabulary (scoresUnder numbers (model.withNoise numbers.noiseBits source t) none text) = word :=
        gapUnder_eq_zero_iff numbers (model.withNoise numbers.noiseBits source t) text (word := word) inUse
      beta_reduce
      by_cases c : rowGap model.usedVocabulary model.logitUnit numbers.noiseBits t
          (model.logits text (text.length - 1)) (source (text.length - 1)) word = 0
      · rw [if_pos c, if_pos (iff.1 c)]
      · rw [if_neg c, if_neg (fun h => c (iff.2 h))]
    rw [e]
    refine (idealMean_row room (fun row : ℕ → ℕ => if rowGap model.usedVocabulary model.logitUnit numbers.noiseBits t
          (model.logits text (text.length - 1)) row word = 0 then (1 : ℝ) else 0)).trans ?_
    rw [sum_boole]
  have e := idealMean_row (vocabulary := vocabulary) room
    (fun row : ℕ → ℕ => weight model.logitUnit clip (Real.exp (-(tilt / 2 ^ numbers.noiseBits))) s
      (rowGap model.usedVocabulary model.logitUnit numbers.noiseBits t (model.logits text (text.length - 1)) row word))
  refine e.le.trans ?_
  rw [sampled, div_le_iff₀ (by positivity), add_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact token low high unit clip (model.logits text (text.length - 1)) inUse used warm s0 s1

theorem idealSampled_nonneg (numbers : ReleasedNumbers) (model : LanguageModel) (t : ℕ) (text : List ℕ) (word : ℕ) :
    0 ≤ idealSampled positions vocabulary numbers model t text word := by
  unfold idealSampled idealProbability
  refine (idealMean_const (positions := positions) (vocabulary := vocabulary) 0).symm.le.trans (idealMean_mono fun source => ?_)
  split <;> norm_num

/-- The sampled rule's probabilities of the words in use add up to 1. -/
theorem idealSampled_sum (numbers : ReleasedNumbers) (model : LanguageModel) (some : 0 < model.usedVocabulary) (t : ℕ) (text : List ℕ) :
    ∑ word ∈ range model.usedVocabulary, idealSampled positions vocabulary numbers model t text word = 1 := by
  unfold idealSampled idealProbability
  rw [← idealMean_sum]
  refine Eq.trans ?_ (idealMean_const (positions := positions) (vocabulary := vocabulary) 1)
  congr 1
  funext source
  beta_reduce
  refine (sum_eq_single_of_mem (firstMaximum model.usedVocabulary
    (scoresUnder numbers (model.withNoise numbers.noiseBits source t) none text))
    (mem_range.2 ((Count.firstMaximum_spec model.usedVocabulary _).1 some)) (fun other _ differs => if_neg differs.symm)).trans (if_pos rfl)

end FlashProve.IdealNoise
