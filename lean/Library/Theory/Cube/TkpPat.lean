-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/TkpPat.lean: a uniform bijection carries a set of size s to each set of size s alike.
-/
import Theory.Cube.Defs

set_option autoImplicit false

namespace Cube.Tkp
open Finset HZ
open scoped Classical

/-! ## A uniform bijection -/

/-- A uniform bijection carries a set of size s to each set of size s alike. -/
theorem mean_map {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (hne : Nonempty (ι ≃ κ)) (S : Finset ι)
    (G : Finset κ → ℝ) :
    (avg fun e : ι ≃ κ => G (S.map e.toEmbedding)) * ((Fintype.card ι).choose #S : ℝ) =
      ∑ U ∈ powersetCard #S (univ : Finset κ), G U := by
  haveI := hne
  have hsym : ∀ S' ∈ powersetCard #S (univ : Finset ι), (avg fun e : ι ≃ κ => G (S'.map e.toEmbedding)) =
      avg fun e : ι ≃ κ => G (S.map e.toEmbedding) := fun S' hS' => by
    have hcard : #S' = #S := (mem_powersetCard.1 hS').2
    obtain ⟨τ, hτ⟩ : ∃ τ : ι ≃ ι, S.map τ.toEmbedding = S' := by
      have e1 : {j // j ∈ S} ≃ {j // j ∈ S'} := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard])
      refine ⟨e1.extendSubtype, eq_of_subset_of_card_le ?_ (by rw [card_map, hcard])⟩
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
      exact e1.extendSubtype_mem i hi
    rw [← avg_equiv (⟨fun e => τ.trans e, fun e => τ.symm.trans e, fun e => Equiv.ext fun x => congrArg e (τ.apply_symm_apply x),
      fun e => Equiv.ext fun x => congrArg e (τ.symm_apply_apply x)⟩ :
      (ι ≃ κ) ≃ (ι ≃ κ)) fun e => G (S.map e.toEmbedding)]
    refine avg_congr fun e => ?_
    rw [← hτ, map_map]
    rfl
  calc (avg fun e : ι ≃ κ => G (S.map e.toEmbedding)) * ((Fintype.card ι).choose #S : ℝ) =
      ∑ S' ∈ powersetCard #S (univ : Finset ι), avg fun e : ι ≃ κ => G (S'.map e.toEmbedding) := by
        rw [sum_congr rfl hsym, sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_comm]
    _ = avg fun e : ι ≃ κ => ∑ S' ∈ powersetCard #S (univ : Finset ι), G (S'.map e.toEmbedding) := (avg_sum _ _).symm
    _ = avg fun _ : ι ≃ κ => ∑ U ∈ powersetCard #S (univ : Finset κ), G U := avg_congr fun e => by
        rw [← map_univ_equiv e, powersetCard_map, sum_map]
        rfl
    _ = _ := avg_const _

end Cube.Tkp
