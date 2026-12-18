-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
open KL.Dsl
set_option maxRecDepth 100000
namespace Sets.Hidden128K
run_cmd Lean.Elab.Command.liftCoreM (Consts.readSpec "hidden-128K" "hidden" (some ["llama-like-128K", "nemotron-like-128K"]))
end Sets.Hidden128K
