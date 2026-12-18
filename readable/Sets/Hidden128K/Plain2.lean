-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Sketch
open KL KL.Menu Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden128
theorem fits2 : @Sketch.fits sketch2 P D ((Shape.usual P).getD 2 Shape.small) ungated = true := by kern
theorem zero2 : bodyZeros.all (·.all sketch2.zero) = true := by pieces 13 4
theorem within2 : bodyWithins.all (·.all sketch2.within) = true := by pieces 5 8
theorem good2 : @Sketch.Good P sketch2 D ((Shape.usual P).getD 2 Shape.small) bodyOnce ungated :=
  @Sketch.Good.mk P _ _ _ _ _ fits2 (List.all_flatten.trans zero2) rfl (List.all_flatten.trans within2)
end Hidden128
