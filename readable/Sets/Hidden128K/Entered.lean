-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Entries
import Sets.Hidden128K.Site
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Hidden128.entries_eq : entries = filed.map (·.1) := (by piecewise : places.flatten.map Consts.Places.entry = fileds.flatten.map (·.1))
