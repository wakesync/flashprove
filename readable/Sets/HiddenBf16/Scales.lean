-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.HiddenBf16.Read
import Consts.Texts.Scales
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Sets.HiddenBf16.scales : scaled spec contents := by rw [scaled_eq]; quick
