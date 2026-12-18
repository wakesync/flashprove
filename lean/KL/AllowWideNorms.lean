-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowWideNorms.lean: wide's norms at the whole step. -/
import KL.BroadParts
namespace Allow.ClassEq.Wide
open KL
theorem outer_is {Z : Broad.Shape} (a : Z.aim = .whole) (i) : @Broad.outer Z i = { KL.Wide.outer i with width := Z.c + 1, floorBits := 34 } := by
  unfold Broad.outer; rw [a]; by_cases z : i = 0 <;> simp [Broad.Aim.outer, Broad.Aim.far, Broad.Aim.more, Broad.Aim.spill, KL.Wide.outer, z]
theorem inner_is {Z : Broad.Shape} (a : Z.aim = .whole) : @Broad.inner Z = { KL.Wide.inner with width := Z.c + 1, floorBits := 34 } := by
  unfold Broad.inner; rw [a]; simp [Broad.Aim.inner, Broad.Aim.near, Broad.Aim.more, Broad.Aim.spill, KL.Wide.inner]
end Allow.ClassEq.Wide
