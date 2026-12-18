-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Sketch
import Lots.PlainWide
open KL KL.Menu Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden8
theorem fits4 : @Sketch.fits sketch4 P D ((Shape.usual P).getD 4 Shape.small) ungated = true := by kern
theorem zero4 : bodyZeros.all (·.all sketch4.zero) = true := by rw [Sketch.zero_eq]; pieces 42 2
theorem within4 : bodyWithins.all (·.all sketch4.within) = true := by pieces 10 8
theorem good4 : @Sketch.Good P sketch4 D ((Shape.usual P).getD 4 Shape.small) bodyOnce ungated :=
  @Sketch.Good.mk P _ _ _ _ _ fits4 (List.all_flatten.trans zero4) rfl (List.all_flatten.trans within4)
end Hidden8
