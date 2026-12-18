-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Laid.Computed0
import Sets.Hidden128K.Laid.Computed1
import Sets.Hidden128K.Laid.Computed2
import Sets.Hidden128K.Laid.Computed3
import Sets.Hidden128K.Laid.Computed4
import Sets.Hidden128K.Laid.Computed5
/- The class's tensors and its frame. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
#known Hidden128.computed
attribute [local instance] Hidden128.P
open Hidden128 in
theorem Sets.Hidden128K.shaped : ∃ Y, onceClass.shapes = .ok Y ∧
    (onceClass.laid Y).1 = ⟨8, 2 ^ 32, 2 ^ 20, 2 ^ 28, [2, 3, 1] ++ .replicate 24 16 ++ [3, 1], 1⟩ :=
  ⟨_, computed.shaped, computed.framed.trans (by swift)⟩
