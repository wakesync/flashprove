-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
open KL.Dsl
set_option maxRecDepth 100000
namespace Sets.Bf16Classifier
run_cmd Lean.Elab.Command.liftCoreM (Consts.readSpec "bf16" "bf16-classifier" (some []))
end Sets.Bf16Classifier
