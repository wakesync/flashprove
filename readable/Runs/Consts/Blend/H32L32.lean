-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Blend.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blend
theorem home32_32_0 : homeOk ⟨8, 13, 32, false⟩ 32 0 := by quick
theorem home32_32_1 : homeOk ⟨8, 13, 32, false⟩ 32 1 := by quick
theorem home32_32_2 : homeOk ⟨8, 13, 32, false⟩ 32 2 := by quick
theorem home32_32_3 : homeOk ⟨8, 13, 32, false⟩ 32 3 := by quick
end Blend
