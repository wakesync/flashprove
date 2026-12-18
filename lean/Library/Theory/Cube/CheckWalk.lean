-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/CheckWalk.lean: a lemma on the walk on the dimension.
-/
import Theory.Cube.Walk
import Theory.Thin.HzCover

set_option autoImplicit false

namespace Cube.Ck
open Finset HZ

/-! ## The walk, rounded up -/

theorem walk_succ_succ (θ : ℝ) (π : ℕ → ℝ) (t m : ℕ) :
    walk θ π (t + 1) (m + 1) = max (θ * walk θ π t m) (π (m + 1) * walk θ π t (m + 1) + (1 - π (m + 1)) * (θ * walk θ π t m)) := rfl

end Cube.Ck
