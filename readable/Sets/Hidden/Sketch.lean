-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Plain
import Sets.Hidden.Data
run_cmd Lean.Elab.Command.liftCoreM (Consts.sketches `Hidden Hidden.P Hidden.D)
noncomputable def Hidden.sketches : List Consts.Sketch := [sketch0, sketch1, sketch2, sketch3, sketch4, sketch5]
