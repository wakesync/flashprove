-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Site
import KL.BridgeIndex
open Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- The published entries read inside the matrix. -/
theorem Hidden128.inside : filed.all (·.1.inside [268435455, 3151]) = true := List.all_flatten.trans (by pieces 35 2)
