-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Plain
import Sets.Hidden8K.Data
run_cmd Lean.Elab.Command.liftCoreM (Consts.sketches `Hidden8 Hidden8.P Hidden8.D)
noncomputable def Hidden8.sketches : List Consts.Sketch := [sketch0, sketch1, sketch2, sketch3, sketch4, sketch5]
