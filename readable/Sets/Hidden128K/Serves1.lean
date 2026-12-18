-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Model
open KL KL.Dsl KL.Narrow KL.Menu Consts Consts.Walked
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden128
theorem serves1 (s) : Serves (hostAt P s 1) model 1 roles1 raw1 := by constructor <;> (revert s; hidden_text; kern)
end Hidden128
