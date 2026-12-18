-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseTree.lean: from one position to all outputs of a length. An output within its classes has a product of weights that is not small; the means multiply, and the sum over the tree of outputs is a power.
-/
import FaceProof.IdealNoiseMean

set_option autoImplicit false

namespace FlashProve.IdealNoise
open Finset

variable {positions vocabulary : ℕ}

/-- The lists of n words below a bound. -/
def lists (bound : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (lists bound n ×ˢ range bound).image fun pair => pair.1 ++ [pair.2]

theorem mem_lists {bound n : ℕ} {output : List ℕ} : output ∈ lists bound n ↔ output.length = n ∧ ∀ word ∈ output, word < bound := by
  induction n generalizing output with
  | zero =>
    simp only [lists, mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact List.length_eq_zero_iff.1 h
  | succ n ih =>
    simp only [lists, mem_image, mem_product, mem_range, Prod.exists]
    constructor
    · rintro ⟨y, w, ⟨hy, hw⟩, rfl⟩
      obtain ⟨h1, h2⟩ := ih.1 hy
      refine ⟨by simp [h1], fun word hword => ?_⟩
      rcases List.mem_append.1 hword with h | h
      · exact h2 _ h
      · rw [List.mem_singleton] at h; omega
    · rintro ⟨h1, h2⟩
      have ne : output ≠ [] := by rintro rfl; simp at h1
      exact ⟨output.dropLast, output.getLast ne, ⟨ih.2 ⟨by simp [h1], fun word hw => h2 _ (List.mem_of_mem_dropLast hw)⟩,
        h2 _ (List.getLast_mem ne)⟩, List.dropLast_append_getLast ne⟩

/-- The sum over the tree: if the terms of the words after each prefix add up to at most Q, the products add up to at most Q^n. -/
theorem tree_sum {bound : ℕ} (q : List ℕ → ℕ → ℝ) (nonneg : ∀ before word, 0 ≤ q before word) {Q : ℝ}
    (each : ∀ before, ∑ word ∈ range bound, q before word ≤ Q) (n : ℕ) :
    ∑ output ∈ lists bound n, ∏ i ∈ range n, q (output.take i) (output.getD i 0) ≤ Q ^ n := by
  have Q0 : 0 ≤ Q := (sum_nonneg fun w _ => nonneg [] w).trans (each [])
  induction n with
  | zero => simp [lists]
  | succ n ih =>
    rw [lists, sum_image (by
      rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h2
      simp only at h1
      rw [h1, h2]), sum_product]
    calc _ = ∑ y ∈ lists bound n, (∏ i ∈ range n, q (y.take i) (y.getD i 0)) * ∑ w ∈ range bound, q y w := by
          refine sum_congr rfl fun y hy => ?_
          have len := (mem_lists.1 hy).1
          rw [mul_sum]
          refine sum_congr rfl fun w _ => ?_
          rw [prod_range_succ]
          congr 1
          · refine prod_congr rfl fun i hi => ?_
            have : i < y.length := by rw [len]; exact mem_range.1 hi
            rw [List.take_append_of_le_length this.le, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
          · rw [← len]; simp
      _ ≤ ∑ y ∈ lists bound n, (∏ i ∈ range n, q (y.take i) (y.getD i 0)) * Q :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (each y) (prod_nonneg fun i _ => nonneg _ _)
      _ = (∑ y ∈ lists bound n, ∏ i ∈ range n, q (y.take i) (y.getD i 0)) * Q := by rw [sum_mul]
      _ ≤ Q ^ n * Q := mul_le_mul_of_nonneg_right ih Q0
      _ = Q ^ (n + 1) := (pow_succ _ _).symm

theorem weight_nonneg (unit : ℤ) (clip : ℕ) {r s : ℝ} (r0 : 0 ≤ r) (s0 : 0 ≤ s) (gap : ℤ) : 0 ≤ weight unit clip r s gap := by
  unfold weight
  refine mul_nonneg (pow_nonneg r0 _) ?_
  split
  · exact s0
  · exact zero_le_one

/-- The same for any gaps. -/
theorem weights_ge {u : ℤ} (pos : 0 < u) (C n L f : ℕ) (g : ℕ → ℤ) (g0 : ∀ i < n, 0 ≤ g i)
    (hsum : ∑ i ∈ range n, min (g i) (u * C) ≤ u * L) {a s : ℝ} (a0 : 0 ≤ a) (s0 : 0 ≤ s) (s1 : s ≤ 1) (sf : 0 < s ∨ f = 0)
    (hc : s = 1 ∨ #{i ∈ range n | g i > u * C} ≤ f) :
    1 ≤ Real.exp (a * L) * (1 / s) ^ f * ∏ i ∈ range n, weight u C (Real.exp (-a)) s (g i) := by
  simp only [weight]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_ite, prod_const, prod_const_one, mul_one]
  generalize hM : ∑ i ∈ range n, (min (g i) (u * C) / u).toNat = M
  generalize #{i ∈ range n | g i > u * C} = k at hc ⊢
  have hML : M ≤ L := by
    have : u * (M : ℤ) ≤ u * L := by
      refine le_trans ?_ hsum
      rw [← hM]; push_cast; rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have h0 : 0 ≤ min (g i) (u * C) := le_min (g0 i (mem_range.1 hi)) (by positivity)
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg h0 pos.le)]
      exact Int.mul_ediv_self_le pos.ne'
    exact_mod_cast le_of_mul_le_mul_left this pos
  have h1 : 1 ≤ Real.exp (a * L) * Real.exp (-a) ^ M := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.one_le_exp
    have : (M : ℝ) ≤ L := by exact_mod_cast hML
    nlinarith
  have h2 : 1 ≤ (1 / s) ^ f * s ^ k := by
    rcases hc with rfl | hk
    · simp
    · rcases sf with sp | rfl
      · calc (1 : ℝ) = (1 / s * s) ^ f := by rw [one_div_mul_cancel sp.ne', one_pow]
          _ = (1 / s) ^ f * s ^ f := mul_pow _ _ _
          _ ≤ (1 / s) ^ f * s ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one s0 s1 hk) (by positivity)
      · obtain rfl : k = 0 := by omega
        simp
  calc (1 : ℝ) ≤ (Real.exp (a * L) * Real.exp (-a) ^ M) * ((1 / s) ^ f * s ^ k) := one_le_mul_of_one_le_of_one_le h1 h2
    _ = _ := by ring

/-- An output within its classes has weights whose product, times the two factors, is at least 1. -/
theorem one_le_of_within (numbers : ReleasedNumbers) (clip : ℕ) (isClip : numbers.clip = clip) (model : LanguageModel)
    (unit : 0 < model.logitUnit) (text output : List ℕ) (inUse : ∀ word ∈ output, word < model.usedVocabulary)
    {sumClass countClass edge : ℕ} (isEdge : edge ∈ numbers.sumEdges[sumClass]?) {tilt s : ℝ} (tilted : 0 ≤ tilt) {f : ℕ}
    (count : CountTilt numbers countClass output.length s f)
    (within : IsWithinClasses numbers model none text output sumClass countClass) :
    1 ≤ Real.exp (tilt * ((edge * (output.length + numbers.pad) * 2 ^ numbers.shift / 2 ^ 14 : ℕ) / 2 ^ numbers.noiseBits)) * (1 / s) ^ f *
      ∏ i ∈ range output.length, weight model.logitUnit clip (Real.exp (-(tilt / 2 ^ numbers.noiseBits))) s
        (gapUnder numbers model none (text ++ output.take i) (output.getD i 0)) := by
  obtain ⟨s0, s1, sf, sc⟩ := count
  obtain ⟨hsum, hcount⟩ := within
  have hsum := hsum edge isEdge
  rw [isClip] at hsum hcount
  have e : tilt * ((edge * (output.length + numbers.pad) * 2 ^ numbers.shift / 2 ^ 14 : ℕ) / 2 ^ numbers.noiseBits) =
      tilt / 2 ^ numbers.noiseBits * (edge * (output.length + numbers.pad) * 2 ^ numbers.shift / 2 ^ 14 : ℕ) := by ring
  rw [e]
  refine weights_ge unit clip output.length _ f _ (fun i hi => gapUnder_nonneg numbers model _ (inUse _ ?_)) hsum (by positivity) s0 s1 sf ?_
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  · rcases sc with h | ⟨limit, isLimit, le⟩
    · exact Or.inl h
    · exact Or.inr ((hcount limit isLimit).trans le)

theorem tilt_pos {tilt : ℝ} {t : ℕ} (warm : 256 < tilt * t) : 0 < tilt := by
  by_contra h
  have : tilt * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Nat.cast_nonneg t)
  linarith

theorem tokenFactor_nonneg {tilt : ℝ} {t : ℕ} (warm : 256 < tilt * t) : 0 ≤ tokenFactor t tilt := by
  unfold tokenFactor
  have h1 : 0 < tilt * t - 256 := by linarith
  have h2 : 0 < tilt * t := by linarith
  positivity

theorem tokenRest_nonneg {tilt s : ℝ} {t : ℕ} (warm : 256 < tilt * t) (clip : ℝ) (s0 : 0 ≤ s) : 0 ≤ tokenRest t clip tilt s := by
  unfold tokenRest
  have := tokenFactor_nonneg warm
  positivity

theorem getD_mem {output : List ℕ} {i : ℕ} (hi : i < output.length) : output.getD i 0 ∈ output := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi

section
variable (numbers : ReleasedNumbers) (low : 16 ≤ numbers.noiseBits) (high : numbers.noiseBits ≤ 48) (clip : ℕ) (isClip : numbers.clip = clip)
  (model : LanguageModel) (unit : 0 < model.logitUnit) (used : model.usedVocabulary ≤ vocabulary) (text : List ℕ) (some : text ≠ [])
  {t sumClass countClass edge : ℕ} (isEdge : edge ∈ numbers.sumEdges[sumClass]?) {tilt s : ℝ} (warm : 256 < tilt * t) {f : ℕ}

include low high isClip unit used some isEdge warm

/-- One output. -/
theorem output_le (output : List ℕ) (inUse : ∀ word ∈ output, word < model.usedVocabulary) (room : text.length + output.length ≤ positions)
    (count : CountTilt numbers countClass output.length s f) :
    idealProbability positions vocabulary (fun source =>
        IsWithinClasses numbers (model.withNoise numbers.noiseBits source t) none text output sumClass countClass) ≤
      Real.exp (tilt * ((edge * (output.length + numbers.pad) * 2 ^ numbers.shift / 2 ^ 14 : ℕ) / 2 ^ numbers.noiseBits)) * (1 / s) ^ f *
        ∏ i ∈ range output.length, (tokenFactor t tilt * idealSampled positions vocabulary numbers model t (text ++ output.take i) (output.getD i 0) +
          tokenRest t (clip / 2 ^ numbers.noiseBits) tilt s) := by
  obtain ⟨s0, s1, _, _⟩ := id count
  have tilted := (tilt_pos warm).le
  have K0 : 0 ≤ Real.exp (tilt * ((edge * (output.length + numbers.pad) * 2 ^ numbers.shift / 2 ^ 14 : ℕ) / 2 ^ numbers.noiseBits)) * (1 / s) ^ f := by
    positivity
  have one := fun source => one_le_of_within numbers clip isClip (model.withNoise numbers.noiseBits source t) unit text output inUse isEdge
    tilted count
  generalize Real.exp (tilt * ((edge * (output.length + numbers.pad) * 2 ^ numbers.shift / 2 ^ 14 : ℕ) / 2 ^ numbers.noiseBits)) * (1 / s) ^ f = K
    at K0 one ⊢
  have len : ∀ i ∈ range output.length, (text ++ output.take i).length - 1 = text.length - 1 + i := by
    intro i hi
    have := mem_range.1 hi
    have : 0 < text.length := List.length_pos_iff.2 some
    rw [List.length_append, List.length_take]; omega
  obtain ⟨F, key⟩ : ∃ F : ℕ → (ℕ → ℕ) → ℝ, ∀ source : ℕ → ℕ → ℕ, ∀ i ∈ range output.length,
      weight model.logitUnit clip (Real.exp (-(tilt / 2 ^ numbers.noiseBits))) s
        (gapUnder numbers (model.withNoise numbers.noiseBits source t) none (text ++ output.take i) (output.getD i 0)) =
      F i (source (text.length - 1 + i)) :=
    ⟨fun i row => weight model.logitUnit clip (Real.exp (-(tilt / 2 ^ numbers.noiseBits))) s
      (rowGap model.usedVocabulary model.logitUnit numbers.noiseBits t (model.logits (text ++ output.take i) (text.length - 1 + i)) row
        (output.getD i 0)), fun source i hi => by rw [gapUnder_withNoise, len i hi]⟩
  calc idealProbability positions vocabulary (fun source =>
        IsWithinClasses numbers (model.withNoise numbers.noiseBits source t) none text output sumClass countClass)
      ≤ idealMean positions vocabulary (fun source => K * ∏ i ∈ range output.length, F i (source (text.length - 1 + i))) := by
        refine idealMean_mono fun source => ?_
        rw [← prod_congr rfl (key source)]
        split
        · rename_i within
          exact one source within
        · exact mul_nonneg K0 (prod_nonneg fun i _ => weight_nonneg _ _ (Real.exp_pos _).le s0 _)
    _ = K * ∏ i ∈ range output.length, idealMean positions vocabulary (fun source => F i (source (text.length - 1 + i))) := by
        rw [idealMean_const_mul, idealMean_prod _ (by omega)]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod (fun i hi => ?_) fun i hi => ?_) K0
        · rw [← idealMean_const (positions := positions) (vocabulary := vocabulary) 0]
          exact idealMean_mono fun source => by
            rw [← key source i hi]; exact weight_nonneg _ _ (Real.exp_pos _).le s0 _
        · have hi' := mem_range.1 hi
          have := mean_weight (positions := positions) numbers low high clip model unit used (text ++ output.take i)
            (by rw [len i hi]; omega) (inUse _ (getD_mem hi')) warm s0 s1
          exact le_of_eq_of_le (congrArg _ (funext fun source => (key source i hi).symm)) this

/-- The mean number of outputs. -/
theorem count_le (n : ℕ) (room : text.length + n ≤ positions) (count : CountTilt numbers countClass n s f) :
    idealMean positions vocabulary (fun source =>
        ((outputsWithin numbers (model.withNoise numbers.noiseBits source t) text n sumClass countClass).ncard : ℝ)) ≤
      idealBound model.usedVocabulary n t (clip / 2 ^ numbers.noiseBits)
        ((edge * (n + numbers.pad) * 2 ^ numbers.shift / 2 ^ 14 : ℕ) / 2 ^ numbers.noiseBits) f tilt s := by
  classical
  obtain ⟨s0, s1, _, _⟩ := id count
  have c0 := tokenFactor_nonneg warm
  have r0 := tokenRest_nonneg warm (clip / 2 ^ numbers.noiseBits) s0
  have K0 : 0 ≤ Real.exp (tilt * ((edge * (n + numbers.pad) * 2 ^ numbers.shift / 2 ^ 14 : ℕ) / 2 ^ numbers.noiseBits)) * (1 / s) ^ f := by
    positivity
  have number : ∀ source : ℕ → ℕ → ℕ,
      ((outputsWithin numbers (model.withNoise numbers.noiseBits source t) text n sumClass countClass).ncard : ℝ) =
      ∑ output ∈ lists model.usedVocabulary n,
        if IsWithinClasses numbers (model.withNoise numbers.noiseBits source t) none text output sumClass countClass then 1 else 0 := by
    intro source
    have : outputsWithin numbers (model.withNoise numbers.noiseBits source t) text n sumClass countClass =
        ↑((lists model.usedVocabulary n).filter fun output =>
          IsWithinClasses numbers (model.withNoise numbers.noiseBits source t) none text output sumClass countClass) := by
      ext output
      simp only [outputsWithin, Set.mem_ofPred_eq, coe_filter, mem_lists, and_assoc]
      rfl
    rw [this, Set.ncard_coe_finset, card_filter]
    push_cast
    rfl
  simp only [number]
  rw [idealMean_sum]
  unfold idealBound
  calc _ ≤ ∑ output ∈ lists model.usedVocabulary n,
        Real.exp (tilt * ((edge * (n + numbers.pad) * 2 ^ numbers.shift / 2 ^ 14 : ℕ) / 2 ^ numbers.noiseBits)) * (1 / s) ^ f *
        ∏ i ∈ range n, (tokenFactor t tilt * idealSampled positions vocabulary numbers model t (text ++ output.take i) (output.getD i 0) +
          tokenRest t (clip / 2 ^ numbers.noiseBits) tilt s) := by
        refine sum_le_sum fun output mem => ?_
        obtain ⟨rfl, inUse⟩ := mem_lists.1 mem
        exact output_le numbers low high clip isClip model unit used text some isEdge warm output inUse room count
    _ = Real.exp (tilt * ((edge * (n + numbers.pad) * 2 ^ numbers.shift / 2 ^ 14 : ℕ) / 2 ^ numbers.noiseBits)) * (1 / s) ^ f *
        ∑ output ∈ lists model.usedVocabulary n, ∏ i ∈ range n,
          (tokenFactor t tilt * idealSampled positions vocabulary numbers model t (text ++ output.take i) (output.getD i 0) +
            tokenRest t (clip / 2 ^ numbers.noiseBits) tilt s) := by rw [mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (tree_sum (fun before word => tokenFactor t tilt *
          idealSampled positions vocabulary numbers model t (text ++ before) word + tokenRest t (clip / 2 ^ numbers.noiseBits) tilt s)
          (fun before word => add_nonneg (mul_nonneg c0 (idealSampled_nonneg _ _ _ _ _)) r0) (fun before => ?_) n) K0
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos model.usedVocabulary with zero | pos
        · rw [zero]; simpa using! c0
        · rw [idealSampled_sum numbers model pos, mul_one]

end

end FlashProve.IdealNoise
