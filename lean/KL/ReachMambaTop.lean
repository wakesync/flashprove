-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaTop.lean: the block's public data. -/
import KL.ReachMambaOne
import KL.ReachMambaFill
namespace KL.Reach.MambaRules
variable [Deal]
theorem small_keys : ∀ q ∈ small, q.1.key ∉ ["triangle", "tile_row", "ends/back", "deal/seat"] ++ large := by simp [small, large]
end KL.Reach.MambaRules
