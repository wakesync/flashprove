-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowLive.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondKit
/-! Written-out forms of definitions. -/
noncomputable section
open scoped Classical
namespace Conditions
def live_old (mask : List ℕ → ℤ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => mask [j] = 1).card
theorem live_eq_old : @live = @live_old := by
  unfold live live_old; simp only [Nat.count_eq_card_filter_range]
end Conditions
