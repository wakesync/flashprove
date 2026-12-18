-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Blend.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blend
theorem moves32 : Moves ⟨8, 13, 32, false⟩ := by unfold Moves; at_hidden; kern
theorem moves64 : Moves ⟨8, 6, 64, false⟩ := by unfold Moves; at_hidden; kern
theorem moves128 : Moves ⟨8, 2, 128, false⟩ := by unfold Moves; at_hidden; kern
theorem moves256 : Moves ⟨8, 1, 256, false⟩ := by unfold Moves; at_hidden; kern
theorem tidy : Blend.sizes.tidy frame := by quick
end Blend
