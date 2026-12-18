-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Model
open KL KL.Dsl KL.Narrow KL.Menu Consts Consts.Walked
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden128
theorem serves0 (s) : Serves (hostAt P s 0) model 0 roles0 raw0 := by constructor <;> (revert s; hidden_text; kern)
end Hidden128
