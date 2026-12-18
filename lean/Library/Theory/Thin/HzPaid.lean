-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HzPaid.lean: A STEP ON DIMENSIONS.

HZ.finrank_inf_ker: cutting a finite-dimensional space by one linear form lowers its dimension by at most 1.
-/
import Theory.Hl1.HzDrop

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HZ
open Finset
open scoped Classical

/-! ## A form that vanishes on a space -/

section
variable {F : Type} [Field F] {σ Λ : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ]

theorem finrank_inf_ker {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] (M : Submodule F V) (φ : V →ₗ[F] F) :
    Module.finrank F M ≤ Module.finrank F (M ⊓ LinearMap.ker φ : Submodule F V) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (LinearMap.ker φ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : Module.finrank F (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_self] at this
  have h4 := Submodule.finrank_le (M ⊔ LinearMap.ker φ)
  omega

end

end HZ
