-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.ClassWalk
import Sets.Hidden8K.Lineup
open KL KL.Dsl KL.Narrow KL.Menu Consts Consts.Walked
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden8
run_cmd Lean.Elab.Command.liftCoreM (walkData `Hidden8 "hidden-8K.model" ["llama-like.constants", "nemotron-like.constants", "general.constants"])
#lift P model
end Hidden8
