-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
open KL.Dsl
set_option maxRecDepth 100000
namespace Sets.Bf16Alone
run_cmd Lean.Elab.Command.liftCoreM (Consts.readSpec "bf16-alone" "bf16-alone" (some []))
end Sets.Bf16Alone
