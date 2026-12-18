-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Plain
import Sets.Hidden128K.Data
run_cmd Lean.Elab.Command.liftCoreM (Consts.sketches `Hidden128 Hidden128.P Hidden128.D)
noncomputable def Hidden128.sketches : List Consts.Sketch := [sketch0, sketch1, sketch2, sketch3]
