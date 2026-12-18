-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Sketch
open KL KL.Menu Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden128
theorem fits1 : @Sketch.fits sketch1 P D ((Shape.usual P).getD 1 Shape.small) ungated = true := by kern
theorem zero1 : bodyZeros.all (·.all sketch1.zero) = true := by pieces 13 4
theorem within1 : bodyWithins.all (·.all sketch1.within) = true := by pieces 5 8
theorem good1 : @Sketch.Good P sketch1 D ((Shape.usual P).getD 1 Shape.small) bodyOnce ungated :=
  @Sketch.Good.mk P _ _ _ _ _ fits1 (List.all_flatten.trans zero1) rfl (List.all_flatten.trans within1)
end Hidden128
