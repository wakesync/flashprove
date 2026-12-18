-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Model
open KL KL.Dsl KL.Narrow KL.Menu Consts Consts.Walked
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden8
theorem graded : model.graded P.budgets P.lines = P := by quick
theorem plainly : @Spec.plainly P model Spec.dial := by quick
theorem tests : rest P model [raw0, raw1, raw2].flatten lines := by quick
theorem lengths : ∀ rows ∈ [1024, 4096, 8192], model.serves rows := by quick
end Hidden8
