-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Told
import Sets.Fastest.Keys
open KL Readable.Roll Consts Fastest
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem quietly : let q := terms 1024; let D := ending.at (flat q 344 1) q.toManner
    ToldFlat quiet D (honesty Z) q (numbered q (ownShape D)) 2 := ⟨by kern, by kern, by kern, by kern⟩
end Fastest
