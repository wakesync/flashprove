-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem zero_0 : (partOf D line 0).zero = bodyZero_0.flatten := (halves 2048 8 (by brisk) (halves 2048 8 (by brisk) (by brisk)))
theorem zero_1 : (partOf D line 1).zero = bodyZero_1.flatten := (halves 2048 8 (by brisk) (halves 2048 8 (by brisk) (by brisk)))
theorem zero_2 : (partOf D line 2).zero = bodyZero_2.flatten := (halves 2048 8 (by brisk) (by brisk))
theorem zero_4 : (partOf D line 4).zero = bodyZero_4.flatten := (by brisk)
end Hidden128
