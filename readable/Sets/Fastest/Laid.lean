-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Open
import Consts.Apart
import Sets.Fastest.Data
/- The format's reach and the plainest weights. -/
open KL KL.Klv KL.Bridge KL.Spec KL.Ends Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem tests : TenTests (byLayer 49 (tenShapes Z)) Z := ⟨⟨by pieces 4 300, by kern, by pieces 2 500, rfl⟩, ⟨by kern, rfl, by kern, rfl⟩, apart (by kern), by kern, by kern⟩
end Fastest
