-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem absent_zero : Reach.absent.once.zero = bodyZero_3.flatten := (Class.absent_zero _).trans (appended 337 (by brisk) (filtered 1516 64 (by brisk) (filtered 1504 64 (by brisk) (filtered 1504 64 (by brisk) (filtered 1504 64 (by brisk) (filtered 1504 64 (by brisk) (by brisk)))))))
theorem zero_3 : (partOf D line 3).zero = bodyZero_3.flatten := .trans (by kern) absent_zero
end Hidden128
