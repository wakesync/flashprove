-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Open
import Consts.Apart
import Consts.Frames
/- The format's reach and the plainest weights. -/
open KL KL.Klv KL.Bridge KL.Spec KL.Ends Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Blend
noncomputable def shapes := setShapes ((base frame 64 16).sets ++ (sizes.laid frame).sets)
theorem tests : MixTests (byLayer 48 shapes) (base frame 64 16) (sizes.laid frame) := ⟨⟨⟨by pieces 3 300, by kern, by kern, by kern⟩, by kern, apart (by kern), by pieces 3 300, by kern, by kern⟩,
  by kern, ⟨by pieces 3 300, by kern, by kern, by pieces 2 500⟩, apart (by kern), by pieces 3 300⟩
theorem small : gains frame = true := by kern
end Blend
