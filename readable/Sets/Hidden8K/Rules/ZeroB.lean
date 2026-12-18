-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden8
attribute [local instance] P D Depth.reach
theorem zero_3 : (partOf D line 3).zero = bodyZero_3.flatten := (halves 2048 8 (by brisk) (halves 2048 8 (by brisk) (halves 2048 8 (by brisk) (halves 2048 8 (by brisk) (by brisk)))))
end Hidden8
