-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/Chain.lean: helpers for the cubes of one part, one after the other.
-/
import Theory.Cube2.Cube

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cube2
open Finset HZ Cube
open scoped Classical

variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {td tm u : ℝ} {r : ℕ}

/-- Labels differ on T. -/
def Inj (T : Finset σ) (ω : σ → Bool × Lab r) : Prop := Set.InjOn (fun j => (ω j).2) (T : Set σ)

/-- Every word on T lies in K. -/
def Free (T : Finset σ) (K : Submodule F (σ → F)) : Prop := ∀ y : σ → F, (∀ j, j ∉ T → y j = 0) → y ∈ K

theorem Free.map {T : Finset σ} {K : Submodule F (σ → F)} (h : Free T K) : K.map (res (F := F) T) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  refine ⟨fun j => if hj : j ∈ T then y ⟨j, hj⟩ else 0, h _ fun j hj => by simp [hj], ?_⟩
  funext j
  show (if hj : (j : σ) ∈ T then y ⟨j, hj⟩ else 0) = y j
  rw [dif_pos j.2]

theorem free_top (T : Finset σ) : Free T (⊤ : Submodule F (σ → F)) := fun _ _ => Submodule.mem_top

/-- A space embeds in its images on sets that cover. -/
theorem finrank_le_images {I : Type} [Fintype I] (T : I → Finset σ) (hT : ∀ j, ∃ i, j ∈ T i) (K : Submodule F (σ → F)) :
    Module.finrank F K ≤ ∑ i, Module.finrank F (K.map (res (F := F) (T i))) := by
  have h1 : ∑ i, Module.finrank F (K.map (res (F := F) (T i))) = Module.finrank F (∀ i, K.map (res (F := F) (T i))) :=
    (Module.finrank_pi_fintype F).symm
  rw [h1]
  let f : K →ₗ[F] ∀ i, K.map (res (F := F) (T i)) := LinearMap.pi fun i =>
    LinearMap.restrict (res (F := F) (T i)) (p := K) (q := K.map (res (F := F) (T i))) fun x hx => Submodule.mem_map_of_mem hx
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  intro x y hxy
  refine Subtype.ext (funext fun j => ?_)
  obtain ⟨i, hi⟩ := hT j
  have h2 := congrArg Subtype.val (congrFun hxy i)
  exact congrFun h2 ⟨j, hi⟩

theorem pot_split {I : Type} [Fintype I] (htd : 0 < td) (htm : 0 < tm) (htm1 : tm ≤ 1) (T : I → Finset σ) (hT : ∀ j, ∃ i, j ∈ T i)
    (K : Submodule F (σ → F)) :
    pot (td * tm) Full K ≤ pot td Full K * ∏ i, tm⁻¹ ^ Module.finrank F (K.map (res (F := F) (T i))) := by
  by_cases hK : ∃ x ∈ K, Full x
  · rw [pot, pot, if_pos hK, if_pos hK, mul_inv, mul_pow, prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_inv₀ htm).2 htm1) (finrank_le_images T hT K))
      (pow_nonneg (inv_nonneg.2 htd.le) _)
  · rw [pot_dead hK, pot_dead hK, zero_mul]

end Cube2
