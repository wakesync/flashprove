-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/CkBlock.lean: for the numbers of a block: ρ from a list, and a lemma on binomial coefficients.

-/
import Theory.Cube2.CkCoef

set_option autoImplicit false

namespace Cube2.Ck
open Finset HZ Cube Cube.Ck Cube2

/-! ## h -/

/-- ρ j from the list l: entry min j J / 2, over 2^Er. -/
noncomputable def rhoF (Er J : ℕ) (l : List ℕ) (j : ℕ) : ℝ := ((l.getD (min j J / 2) 0 : ℕ) : ℝ) / 2 ^ Er

/-! ## Q -/

theorem choose_next (c j : ℕ) : c.choose j * (c - j) / (j + 1) = c.choose (j + 1) := by
  rw [← Nat.choose_succ_right_eq c j, Nat.mul_div_cancel _ (Nat.succ_pos j)]

end Cube2.Ck
