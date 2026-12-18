-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
open KL.Dsl
set_option maxRecDepth 100000
namespace Sets.Hidden8K
run_cmd Lean.Elab.Command.liftCoreM (Consts.readSpec "hidden-8K" "hidden" (some ["llama-like", "nemotron-like", "general"]))
end Sets.Hidden8K
