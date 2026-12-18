-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf1616K128K.Spec
import Consts.Frames
import Consts.Texts.Under
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Consts
namespace Sets.Bf1616K128K
theorem walk (n K) : read.walk = .ok (Floats.long n K).bare := show read.walk = .ok (Floats.long 0 { g := 0 }).bare by kern
end Sets.Bf1616K128K
