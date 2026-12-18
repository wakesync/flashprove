-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Counting/Dist/Cube.lean: the tail of the quick checker's series for cubes of any dimension r (after Theory/Cube2/CkVCube.lean and
CkVCoef.lean, which are typed for r = 10 and whose steps are imported).
-/
import Theory.Cube2.CkVCoef

set_option autoImplicit false

namespace Counting.Cert.Dk
open Finset HZ Cube Cube.Ck Cube2 Cube2.Ck Cube2.Ck.V

noncomputable section

/-- 2 base^(r+1) (y / tm)^(K+1) / (K+1)! over 2^320; base over 2^48, y = Y / 2^40, tm = tmn / 2^16, K1 = K + 1. -/
def tailG (r K1 base Y tmn : ℕ) : ℕ :=
  (base ^. (r +. ♮1) *. Y ^. K1 <<. ♮321) /. (tmn ^. K1 *. fac K1 <<. ♮48 *. (r +. ♮1) +. ♮24 *. K1) +. ♮1

attribute [local irreducible] fy

theorem tailG_eq (r K1 base Y tmn : ℕ) :
    tailG r K1 base Y tmn = base ^ (r + 1) * Y ^ K1 * 2 ^ 321 / (tmn ^ K1 * K1.factorial * 2 ^ (48 * (r + 1) + 24 * K1)) + 1 := by
  rw [← fac_eq, ← shl_eq, ← shl_eq]
  rfl

end

end Counting.Cert.Dk
