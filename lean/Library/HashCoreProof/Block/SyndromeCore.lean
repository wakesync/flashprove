-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Block/SyndromeCore.lean: a one-round lemma of the syndrome test: the draw by groups.
-/
import Theory.Hl1.HzLine
import Theory.Hl1.HzDraw

set_option autoImplicit false

namespace FlashProve.Blocks
open Finset
open scoped Classical
variable {K ι κ V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- **The draw by groups** misses a set of more than e places seldom. -/
theorem groups_miss_of_lt {Γ W : Type} [Fintype ι] [Fintype Γ] [Fintype W] (γ : ι → Γ) (pick : Γ → W → ι) (lo : ℕ)
    (hlo : ∀ j, lo ≤ #{w | pick (γ j) w = j}) {Z : Finset ι} {e : ℕ} (hZ : e < #Z) :
    #{ω : Γ → W | ∀ g, pick g (ω g) ∉ Z} * Fintype.card W ^ (e + 1) ≤ (Fintype.card W - lo) ^ (e + 1) * Fintype.card (Γ → W) := by
  obtain ⟨Y, hY, cY⟩ := exists_subset_card_eq (n := e + 1) hZ
  have := HZ.groups_miss γ pick lo hlo Y
  rw [cY, Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  exact (Nat.mul_le_mul_right _ (card_le_card fun ω h => by
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    exact fun g m => h g (hY m))).trans this

end FlashProve.Blocks
