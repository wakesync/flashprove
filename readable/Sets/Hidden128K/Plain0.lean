-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Sketch
open KL KL.Menu Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden128
theorem fits0 : @Sketch.fits sketch0 P D ((Shape.usual P).getD 0 Shape.small) ungated = true := by kern
theorem zero0 : bodyZeros.all (·.all sketch0.zero) = true := by pieces 13 4
theorem within0 : bodyWithins.all (·.all sketch0.within) = true := by pieces 5 8
theorem good0 : @Sketch.Good P sketch0 D ((Shape.usual P).getD 0 Shape.small) bodyOnce ungated :=
  @Sketch.Good.mk P _ _ _ _ _ fits0 (List.all_flatten.trans zero0) rfl (List.all_flatten.trans within0)
end Hidden128
