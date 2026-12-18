-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
open KL.Dsl
set_option maxRecDepth 100000
namespace Sets.Bf1616K128K
run_cmd Lean.Elab.Command.liftCoreM (Consts.readSpec "bf16" "long-bf16" (some []))
end Sets.Bf1616K128K
