-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.HiddenBf16.Spec
import Consts.Frames
import Consts.Texts.Under
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Consts
namespace Sets.HiddenBf16
theorem walk (n) : read.walk = .ok (Blend.lineup n).bare := show read.walk = .ok (Blend.lineup 0).bare by kern
end Sets.HiddenBf16
