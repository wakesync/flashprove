-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Blend.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blend
theorem home32_31_0 : homeOk ⟨8, 13, 32, false⟩ 31 0 := by quick
theorem home32_31_1 : homeOk ⟨8, 13, 32, false⟩ 31 1 := by quick
theorem home32_31_2 : homeOk ⟨8, 13, 32, false⟩ 31 2 := by quick
theorem home32_31_3 : homeOk ⟨8, 13, 32, false⟩ 31 3 := by quick
end Blend
