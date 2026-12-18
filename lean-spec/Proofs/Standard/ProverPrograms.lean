-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.ProverPrograms
import Proofs.Earlier.Protocol
import Proofs.Standard.Basic

/-! Written-out forms of definitions. -/
noncomputable section
open scoped Classical
namespace Statements

def coefficients_old {R : Type} [CommRing R] (D : ℕ) (f : R → R) : ℕ → R :=
  if h : ∃ a : ℕ → R, ∀ x, f x = ∑ i ∈ Finset.range (D + 1), a i * x ^ i
  then h.choose else 0

theorem coefficients_eq_old {R : Type} [CommRing R] (D f) : coefficients (R := R) id D f = coefficients_old D f := by
  unfold coefficients coefficients_old chosen; dsimp only [id]; split <;> rfl

end Statements
