-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/Block.lean: the sums of the blocks that a word meets, with a bound by the number of its non-zero items in each block.
Compare Theory/Cube/Walk.lean.
-/
import Theory.Cube2.Rho
import Theory.Cube.Walk

set_option autoImplicit false

namespace Cube2
open Finset HZ Cube
open scoped Classical

section Sub
variable {F : Type} [Field F] {J Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ] [Nonempty Λ]

/-- Rho on any index set, for a word whose non-zero places are exactly S. -/
theorem rho_sub {φ : Λ → F} {ρ : ℕ → ℝ} (hρ : Rho φ ρ) (y : J → F) (S : Finset J) (hS : 1 ≤ #S) (h1 : ∀ i ∈ S, y i ≠ 0)
    (h0 : ∀ i, i ∉ S → y i = 0) (a : F) :
    share (fun l : J → Λ => ∑ i, φ (l i) * y i = a) ≤ ρ #S := by
  obtain ⟨e⟩ : Nonempty (Fin #S ≃ S) := ⟨S.equivFin.symm⟩
  have hz := hρ #S hS (fun t => y (e t)) (fun t => h1 _ (e t).2) a
  refine le_trans (le_of_eq ?_) hz
  have key := avg_comp (Λ := Λ) (fun t : Fin #S => ((e t : S) : J)) (fun s t h => e.injective (Subtype.ext h))
    (fun r => if ∑ i, φ (r i) * y (e i) = a then (1 : ℝ) else 0)
  unfold share
  rw [← key]
  refine avg_congr fun l => ?_
  have hs : ∑ i, φ (l i) * y i = ∑ t, φ (l (e t)) * y (e t) := by
    rw [← sum_subset (subset_univ S) (fun i _ hi => by rw [h0 i hi, mul_zero])]
    rw [← sum_coe_sort S]
    exact (Equiv.sum_comp e (fun i : S => φ (l i) * y i)).symm
  simp only [hs, Function.comp]

end Sub

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {θ : ℝ}

section Bl
variable {J B Λ : Type} [Fintype J] [DecidableEq J] [DecidableEq B] [Fintype Λ] [Nonempty Λ]

/-- One block with j non-zero items. -/
theorem block_bound2 (hθ : 0 < θ) (good : V → Prop) (φ : Λ → F) {q : ℝ} (hq : 0 ≤ q)
    (hφ : ∀ a, (#{l | φ l = a} : ℝ) ≤ q * Fintype.card Λ) {ρ : ℕ → ℝ} (hρ : Rho φ ρ) (v : ℕ) {h : ℝ} (hh0 : 0 ≤ h)
    (Z : V →ₗ[F] (J → F)) (blk : J → B) (b : B) (Zs : Finset J) (hj : 1 ≤ #{o ∈ Zs | blk o = b})
    (hh : ∀ m, 1 ≤ m → m ≤ Module.finrank F V → walk θ (fun m => min (ρ #{o ∈ Zs | blk o = b}) (q ^ m)) v m ≤ h)
    (hg : ∀ x, good x → (∀ o ∈ Zs, Z x o ≠ 0) ∧ ∀ o, o ∉ Zs → Z x o = 0) (K : Submodule F V) :
    (avg fun l : J → Fin v → Λ => pot θ good (K ⊓ cutB φ Z blk l b)) ≤ pot θ good K * h := by
  obtain ⟨o0, ho0⟩ := card_pos.1 hj
  obtain ⟨ho0Z, ho0b⟩ := mem_filter.1 ho0
  have hgood : ∀ x, good x → (mask blk b ∘ₗ Z) x ≠ 0 := fun x hx h0 => by
    have := congrFun h0 o0
    rw [LinearMap.comp_apply, mask_apply, if_pos ho0b] at this
    exact (hg x hx).1 o0 ho0Z this
  have hstay : ∀ (i : Fin v) (K : Submodule F V), (∃ x ∈ K, good x) →
      share (fun m : J → Λ => K ≤ LinearMap.ker (formJ (fun _ => φ) m ∘ₗ (mask blk b ∘ₗ Z))) ≤
        (fun m => min (ρ #{o ∈ Zs | blk o = b}) (q ^ m)) (Module.finrank F (K.map (mask blk b ∘ₗ Z))) := fun i K hK => by
    refine le_min ?_ ?_
    · obtain ⟨x, hxK, hx⟩ := hK
      refine le_trans (share_mono (E' := fun m : J → Λ => ∑ i, φ (m i) * (mask blk b ∘ₗ Z) x i = 0) fun m hm => ?_) ?_
      · have := LinearMap.mem_ker.1 (hm hxK)
        rwa [LinearMap.comp_apply, formJ_apply] at this
      · refine rho_sub hρ _ _ hj (fun o ho => ?_) (fun o ho => ?_) 0
        · obtain ⟨h1, h2⟩ := mem_filter.1 ho
          rw [LinearMap.comp_apply, mask_apply, if_pos h2]
          exact (hg x hx).1 o h1
        · rw [LinearMap.comp_apply, mask_apply]
          split_ifs with hb
          · exact (hg x hx).2 o fun hZ => ho (mem_filter.2 ⟨hZ, hb⟩)
          · rfl
    · refine le_trans (le_of_eq ?_) (few (fun _ => φ) hq (fun _ a => hφ a) (K.map (mask blk b ∘ₗ Z)))
      unfold share
      refine avg_congr fun m => ?_
      have e : K ≤ LinearMap.ker (formJ (fun _ => φ) m ∘ₗ (mask blk b ∘ₗ Z)) ↔
          ∀ y ∈ K.map (mask blk b ∘ₗ Z), ∑ j, φ (m j) * y j = 0 := by
        constructor
        · rintro hK _ ⟨x, hx, rfl⟩
          have := LinearMap.mem_ker.1 (hK hx)
          rwa [LinearMap.comp_apply, formJ_apply] at this
        · intro hK x hx
          rw [LinearMap.mem_ker, LinearMap.comp_apply, formJ_apply]
          exact hK _ ⟨x, hx, rfl⟩
      by_cases hc : K ≤ LinearMap.ker (formJ (fun _ => φ) m ∘ₗ (mask blk b ∘ₗ Z))
      · rw [if_pos hc, if_pos (e.1 hc)]
      · rw [if_neg hc, if_neg (fun h' => hc (e.2 h'))]
  have hms := many_steps hθ good (mask blk b ∘ₗ Z) hgood (fun (_ : Fin v) (m : J → Λ) => formJ (fun _ => φ) m)
    (fun m => min (ρ #{o ∈ Zs | blk o = b}) (q ^ m)) hstay K
  rw [Fintype.card_fin] at hms
  have hw : walk θ (fun m => min (ρ #{o ∈ Zs | blk o = b}) (q ^ m)) v (Module.finrank F (K.map (mask blk b ∘ₗ Z))) ≤ h := by
    rcases Nat.eq_zero_or_pos (Module.finrank F (K.map (mask blk b ∘ₗ Z))) with h0 | h0
    · rw [h0, walk_at0]
      exact hh0
    · exact hh _ h0 ((Submodule.finrank_map_le _ K).trans (Submodule.finrank_le K))
  calc (avg fun l : J → Fin v → Λ => pot θ good (K ⊓ cutB φ Z blk l b))
      = avg fun ω : Fin v → J → Λ => pot θ good (K ⊓ ⨅ i, LinearMap.ker (formJ (fun _ => φ) (ω i) ∘ₗ (mask blk b ∘ₗ Z))) :=
        avg_equiv (Equiv.piComm fun (_ : J) (_ : Fin v) => Λ)
          (fun ω : Fin v → J → Λ => pot θ good (K ⊓ ⨅ i, LinearMap.ker (formJ (fun _ => φ) (ω i) ∘ₗ (mask blk b ∘ₗ Z))))
    _ ≤ _ := hms
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (pot_nonneg hθ good K)

end Bl

end Cube2
