-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
open KL Lean Consts
run_cmd Elab.Command.liftCoreM do quoted `Consts.exp16 (bare (Ints.exp16 17 true)); quoted `Consts.weights16 (Ints.exp16 17 true).weights
