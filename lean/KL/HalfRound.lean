-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HalfRound.lean: a binary fold at half the distance. -/
import KL.Half
import KL.Draws
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
section
variable {F : Type} [Field F] {r y K x x' : List ℕ → F} {n m e N : ℕ} {α : Type} {a : α → ℕ → F} {point : α → List F} {ts : List F}
theorem fold_line (t : F) (f : List ℕ → F) (i l) : foldF (lineWeights t) 1 f (i :: l) = (1 - t) * f (i :: 0 :: l) + t * f (i :: 1 :: l) := by
  simp [foldF, sum_range_succ, lineWeights]
theorem folds_cons (t : F) (f : List ℕ → F) : foldsF (t :: ts) f = foldsF ts (foldF (lineWeights t) 1 f) := rfl
theorem folds_last (t : F) (f : List ℕ → F) (i l) : foldsF (ts ++ [t]) f (i :: l) = (1 - t) * foldsF ts f (i :: 0 :: l) + t * foldsF ts f (i :: 1 :: l) := by
  rw [← fold_line]; simp [foldsF]
/-- Folds keep what is linear. -/
theorem folds_sum {ι : Type} (s : Finset ι) (c : ι → F) (u : ι → ℕ) {i : ℕ} : ∀ (ts : List F) {x : List ℕ → F} {f : ι → List ℕ → F},
    (∀ l, In l (.replicate ts.length 1) → x (i :: l) = ∑ j ∈ s, f j (u j :: l) * c j) → foldsF ts x [i] = ∑ j ∈ s, foldsF ts (f j) [u j] * c j
  | [], _, _, h => h [] .nil
  | t :: ts, _, _, h => folds_sum s c u ts fun l hl => by
    simp only [fold_line, h _ (.cons zero_le_one hl), h _ (.cons le_rfl hl), mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
theorem sample_mix {a : ℕ → F} {pt : List F} {x x₀ x₁ x₂ : List ℕ → F} (c₀ c₁ c₂ : F)
    (h : ∀ i < n, ∀ l, In l (.replicate pt.length 1) → x (i :: l) = x₀ (i :: l) * c₀ + x₁ (i :: l) * c₁ + x₂ (i :: l) * c₂) :
    sampleF a n pt x = sampleF a n pt x₀ * c₀ + sampleF a n pt x₁ * c₁ + sampleF a n pt x₂ * c₂ := by
  simp only [sampleF, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [folds_sum univ ![c₀, c₁, c₂] (fun _ => i) pt (f := ![x₀, x₁, x₂]) fun l hl => by simpa [Fin.sum_univ_three] using h i (mem_range.1 hi) l hl]
  simp [Fin.sum_univ_three]; ring
/-- So many coins with true samples leave a near matrix with true samples before the fold. -/
theorem sampled_back (tells : tellsF r y K n m e N a point) (long : ∀ s, (point s).length = N) (low : ts.length < N) {v slope : α → F} (G : Finset F) (many : e + 2 ≤ #G)
    (all : ∀ t ∈ G, sampledF r y K n m e N a point (ts ++ [t]) fun s => v s + (t - (point s).getD ts.length 0) * slope s) : sampledF r y K n m e N a point ts v := by
  classical
  choose! x near true using all
  obtain ⟨t₀, h₀, t₁, h₁, ne⟩ := one_lt_card.1 (show 1 < #G by omega)
  replace ne : t₁ - t₀ ≠ 0 := sub_ne_zero.2 ne.symm
  have line t (ht : t ∈ G) := tells ts ![t₀, t₁, t] ![x t₀, x t₁, x t] low (by simp [Fin.forall_fin_succ, *]) fun s => by
    rw [sample_mix (x₀ := x t₀) (x₁ := x t₁) (x₂ := x t) (t₁ - t) (t - t₀) (t₀ - t₁) fun i _ l _ => by simp; ring]
    simp only [List.length_append, List.length_singleton] at true
    rw [true _ h₀, true _ h₁, true _ ht]; ring
  simp only [levelF, sampledF, List.length_append, List.length_singleton] at near true ⊢
  rw [show N - ts.length = N - (ts.length + 1) + 1 by omega, List.replicate_succ]
  let L (t : F) (l : List ℕ) := x t₀ l + (t - t₀) / (t₁ - t₀) * (x t₁ l - x t₀ l)
  let X (l : List ℕ) := L (l.getD 1 0) (l.headD 0 :: l.drop 2)
  have hX (i j : ℕ) (l) : X (i :: j :: l) = L j (i :: l) := rfl
  refine ⟨X, ⟨fun o ho l hl => ?_, by_contra fun far => ?_⟩, fun s => ?_⟩
  · obtain _ | @⟨j, _, l, _, hj, hl⟩ := hl
    have a₀ := (near _ h₀).1 o ho l hl
    have a₁ := (near _ h₁).1 o ho l hl
    simp only [hX, L, add_mul, mul_assoc, sub_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← a₀, ← a₁, folds_last]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals field_simp; push_cast; ring
  · obtain ⟨B, sub, size⟩ := exists_subset_card_eq (s := {i ∈ range n | ¬ ∀ l, In l (1 :: .replicate (N - (ts.length + 1)) 1) → X (i :: l) = foldsF ts r (i :: l)}) (n := e + 1)
      (not_le.1 fun g => far ⟨_, g, fun _ hi hi' => not_not.1 fun ne => hi' (mem_filter.2 ⟨mem_range.2 hi, ne⟩)⟩)
    have pick t (ht : t ∈ G) : ∃ i ∈ B, ∀ l, In l (.replicate (N - (ts.length + 1)) 1) → L t (i :: l) = foldsF (ts ++ [t]) r (i :: l) := by
      obtain ⟨C, hC, h⟩ := (near t ht).2
      obtain ⟨i, hi, out⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := B) (by omega)
      have hn := mem_range.1 (mem_filter.1 (sub hi)).1
      refine ⟨i, hi, fun l hl => Eq.trans ?_ (h i hn out l hl)⟩
      have := line t ht i hn l hl
      simp at this
      simp only [L]; field_simp; linear_combination this
    choose! f hf hf' using pick
    refine absurd (card_le_card_of_injOn f hf fun t ht u hu eq => by_contra fun tu => (mem_filter.1 (sub (hf t ht))).2 fun l hl => ?_) (by omega)
    obtain _ | @⟨j, _, l, _, hj, hl⟩ := hl
    have a₀ := hf' t ht l hl
    have a₁ := eq ▸ hf' u hu l hl
    simp only [folds_last, hX, L, div_eq_mul_inv] at a₀ a₁ ⊢
    refine mul_left_cancel₀ (sub_ne_zero.2 tu) ?_
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · push_cast; linear_combination t * a₁ - u * a₀
    · push_cast; linear_combination (t - 1) * a₁ - (u - 1) * a₀
  · have hs := long s ▸ low
    rw [List.drop_eq_getElem_cons hs, ← List.getD_eq_getElem _ 0 hs]
    generalize hq : (point s).getD ts.length 0 = q
    show sampleF (a s) n _ (foldF (lineWeights q) 1 X) = _
    refine (sample_mix (x₀ := x t₀) (x₁ := x t₁) (x₂ := 0) (1 - (q - t₀) / (t₁ - t₀)) ((q - t₀) / (t₁ - t₀)) 0 fun i _ l _ => ?_).trans ?_
    · simp only [fold_line, hX, L]; push_cast; ring
    · rw [true _ h₀, true _ h₁, hq]; field_simp; ring
end

variable {p : ℕ} [Big p] {counts : List ℕ}
/-- **A round.** -/
theorem half_round (l : ℕ) (inside : 0 < counts.getD l 0) (few : counts.sum ≤ 2 ^ 60) {r y K : List ℕ → ZMod p} {n m e N : ℕ} {α : Type} {a : α → ℕ → ZMod p} {point : α → List (ZMod p)}
    {ts : List (ZMod p)} (tells : tellsF r y K n m e N a point) (long : ∀ s, (point s).length = N) (low : ts.length < N) (v slope : α → ZMod p) :
    Pr counts (fun raw => sampledF r y K n m e N a point (ts ++ [coinsOf p raw l 0]) (fun s => v s + (coinsOf p raw l 0 - (point s).getD ts.length 0) * slope s) ∧
      ¬ sampledF r y K n m e N a point ts v) ≤ up (errLine p e) := by
  classical
  refine Pr_unless fun no => ?_
  refine (law_field (fun _ : Unit => (l, 0)) (injective_of_subsingleton _) (fun _ => inside) few
    fun c => sampledF r y K n m e N a point (ts ++ [c ()]) fun s => v s + (c () - (point s).getD ts.length 0) * slope s).trans (up_mono ?_)
  rw [Fintype.card_unit, pow_one, errLine]
  refine div_le_div_of_nonneg_right (mul_le_mul_right ?_ _) zero_le
  rw [← card_image_of_injective (f := (· ())) _ fun c c' e => funext fun _ => e]
  norm_cast
  refine not_lt.1 fun h => no (sampled_back tells long low (slope := slope) _ h fun c hc => ?_)
  obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
  exact (mem_filter.1 hc').2
end KL
