-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.ClassWalk
import Sets.Hidden128K.Lineup
open KL KL.Dsl KL.Narrow KL.Menu Consts Consts.Walked
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden128
run_cmd Lean.Elab.Command.liftCoreM (walkData `Hidden128 "hidden-128K.model" ["llama-like-128K.constants", "nemotron-like-128K.constants"])
#lift P model
end Hidden128
