-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Blend.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blend
theorem home64_1_0 : homeOk ⟨8, 6, 64, false⟩ 1 0 := by quick
theorem home64_1_1 : homeOk ⟨8, 6, 64, false⟩ 1 1 := by quick
theorem home64_1_2 : homeOk ⟨8, 6, 64, false⟩ 1 2 := by quick
theorem home64_1_3 : homeOk ⟨8, 6, 64, false⟩ 1 3 := by quick
end Blend
