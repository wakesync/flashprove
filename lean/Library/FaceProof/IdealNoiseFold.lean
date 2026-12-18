-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseFold.lean: how many 32-bit numbers fold to at most m.
-/
import FaceProof.IdealNoiseTable

set_option autoImplicit false

namespace FlashProve.IdealNoise
open Finset

theorem card_fin_filter (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : #{w : Fin n | p w} = #{w ∈ range n | p w} := by
  refine card_bij (fun w _ => (w : ℕ)) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, mem_range] at hw ⊢
    exact ⟨w.2, hw⟩
  · intro a _ b _ h
    exact Fin.ext h
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simp only [mem_filter, mem_univ, true_and]; exact hb.2, rfl⟩

theorem card_fold_le (m : ℕ) : #{w : Fin (2 ^ 32) | fold w ≤ m} ≤ 2 * (m + 1) := by
  rw [card_fin_filter (2 ^ 32) (fun w => fold w ≤ m)]
  calc #{w ∈ range (2 ^ 32) | fold w ≤ m} ≤ #(range (m + 1) ∪ Ico (2 ^ 32 - 1 - m) (2 ^ 32)) := by
        apply card_le_card
        intro w
        simp only [mem_filter, mem_range, mem_union, mem_Ico, fold]
        split <;> omega
    _ ≤ #(range (m + 1)) + #(Ico (2 ^ 32 - 1 - m) (2 ^ 32)) := card_union_le _ _
    _ ≤ 2 * (m + 1) := by
        rw [card_range, Nat.card_Ico]; omega

theorem le_card_fold {m : ℕ} (small : m < 2 ^ 31) : 2 * (m + 1) ≤ #{w : Fin (2 ^ 32) | fold w ≤ m} := by
  rw [card_fin_filter (2 ^ 32) (fun w => fold w ≤ m)]
  calc 2 * (m + 1) = #(range (m + 1)) + #(Ico (2 ^ 32 - 1 - m) (2 ^ 32)) := by
        rw [card_range, Nat.card_Ico]; omega
    _ = #(range (m + 1) ∪ Ico (2 ^ 32 - 1 - m) (2 ^ 32)) := by
        rw [card_union_of_disjoint]
        rw [disjoint_left]
        intro w
        simp only [mem_range, mem_Ico]
        omega
    _ ≤ #{w ∈ range (2 ^ 32) | fold w ≤ m} := by
        apply card_le_card
        intro w
        simp only [mem_filter, mem_range, mem_union, mem_Ico, fold]
        split <;> omega

end FlashProve.IdealNoise
