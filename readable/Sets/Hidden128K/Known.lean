-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.ClassTests
import Sets.Hidden128K.Once
import Sets.Hidden128K.Site
/- What the text computes of the layout, as closed terms. -/
run_cmd Lean.Elab.Command.liftCoreM (Consts.knownData `Hidden128 Hidden128.P "Sets/Hidden128K")
