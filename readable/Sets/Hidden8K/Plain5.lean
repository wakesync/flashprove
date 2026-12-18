-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Sketch
import Lots.PlainWide
open KL KL.Menu Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden8
theorem fits5 : @Sketch.fits sketch5 P D ((Shape.usual P).getD 5 Shape.small) ungated = true := by kern
theorem zero5 : bodyZeros.all (·.all sketch5.zero) = true := by rw [Sketch.zero_eq]; pieces 42 2
theorem within5 : bodyWithins.all (·.all sketch5.within) = true := by pieces 10 8
theorem good5 : @Sketch.Good P sketch5 D ((Shape.usual P).getD 5 Shape.small) bodyOnce ungated :=
  @Sketch.Good.mk P _ _ _ _ _ fits5 (List.all_flatten.trans zero5) rfl (List.all_flatten.trans within5)
end Hidden8
