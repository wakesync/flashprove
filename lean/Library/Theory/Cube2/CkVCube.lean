-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/CkVCube.lean: what a table of a cube's weights says in the reals.
-/
import Theory.Cube2.CkV0

set_option autoImplicit false

namespace Cube2.Ck.V
open Finset HZ Cube Cube.Ck Cube2 Cube2.Ck

noncomputable section

/-- What a table v says in the reals: w 0 = 1, the table up to K, the plain bound above. -/
def wV (K : ℕ) (B ti : ℝ) (v : ℕ → ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k ≤ K then (v (k - 1) : ℝ) * k.factorial / 2 ^ 320 else B * ti ^ k

end

end Cube2.Ck.V
