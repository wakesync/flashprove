-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Open
import Consts.Apart
import Consts.Frames
/- The format's reach and the plainest weights. -/
open KL KL.Klv KL.Bridge KL.Spec KL.Ends Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Alone
noncomputable def shapes := setShapes (base Floats.alone 64 16).sets
theorem tests : FloatTests (byLayer 51 shapes) (base Floats.alone 64 16) := ⟨⟨by pieces 3 300, by kern, by kern, by kern⟩, by kern, apart (by kern), by pieces 3 300, by kern, by kern⟩
theorem small : gains Floats.alone = true := by kern
end Alone
