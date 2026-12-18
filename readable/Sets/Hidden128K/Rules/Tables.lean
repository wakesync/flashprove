-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Whole
import Sets.Hidden128K.Data
open Lean Elab Command Consts.Class
run_cmd liftCoreM (classTables `Hidden128 Hidden128.P Hidden128.D)
abbrev Hidden128.cells := KL.Ints.exp16 17 true
