-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Sketch
open KL KL.Menu Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden128
theorem fits3 : @Sketch.fits sketch3 P D ((Shape.usual P).getD 3 Shape.small) ungated = true := by kern
theorem zero3 : bodyZeros.all (·.all sketch3.zero) = true := by pieces 13 4
theorem within3 : bodyWithins.all (·.all sketch3.within) = true := by pieces 5 8
theorem good3 : @Sketch.Good P sketch3 D ((Shape.usual P).getD 3 Shape.small) bodyOnce ungated :=
  @Sketch.Good.mk P _ _ _ _ _ fits3 (List.all_flatten.trans zero3) rfl (List.all_flatten.trans within3)
end Hidden128
