-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.ClassTests
import Sets.Hidden8K.Once
import Sets.Hidden8K.Site
/- What the text computes of the layout, as closed terms. -/
run_cmd Lean.Elab.Command.liftCoreM (Consts.knownData `Hidden8 Hidden8.P "Sets/Hidden8K")
