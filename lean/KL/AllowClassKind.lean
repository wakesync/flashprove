-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowClassKind.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondKit
import KL.MenuLineTotal
namespace Allow.ClassKind
open KL KL.Spec
theorem extra_eq [Reach] : Conditions.extraBits Reach.long = Reach.more := by
  unfold Conditions.extraBits Reach.more; cases Reach.long <;> rfl
theorem positions_eq [Reach] : Conditions.hiddenPositions Reach.long = 32 * Reach.spans := by
  unfold Conditions.hiddenPositions Conditions.extraBits Reach.spans; cases Reach.long <;> rfl
theorem spans_eq [Reach] : Conditions.hiddenPositions Reach.long / 32 = Reach.spans := by rw [positions_eq]; omega
end Allow.ClassKind
