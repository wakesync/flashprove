-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem spec_eq : P.spec = "" := by unfold P; brisk
theorem line_eq : narrowing D = some line := by
  rw [narrowing, if_neg (by unfold P; brisk), readLines]; simp only [ofList_get]; unfold P; brisk
end Hidden128
