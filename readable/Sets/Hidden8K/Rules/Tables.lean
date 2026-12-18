-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Whole
import Sets.Hidden8K.Data
open Lean Elab Command Consts.Class
run_cmd liftCoreM (classTables `Hidden8 Hidden8.P Hidden8.D)
