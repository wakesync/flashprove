-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HzDrop.lean: ONE DEFINITION.

HZ.res: a word restricted to the places T, as a linear map. No theorem stands here.
-/
import Theory.Hl1.HzAvg

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HZ
open Finset
open scoped Classical

/-! ## Forms, cuts, survivors -/

section
variable {F : Type*} [Field F] {σ Λ : Type*} [Fintype σ] [DecidableEq σ] [Fintype Λ] (φ : Λ → F)

/-- The places T of a word. -/
def res (T : Finset σ) : (σ → F) →ₗ[F] (T → F) := LinearMap.funLeft F F Subtype.val

end

end HZ
