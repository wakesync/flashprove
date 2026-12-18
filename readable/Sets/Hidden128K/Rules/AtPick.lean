-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem atPick_eq : pickParts = (given pickParts atPick) := placed (by brisk) (lean_agrees (K := superParts) (f := mixedAt) (by brisk) (by any_layer)) (by brisk)
theorem oncePick : (given pickParts atPick).takes (has (given pickParts atPick) leaner) leaner.once = true := lean_takes (K := superParts) (f := mixedAt) (by brisk) ⟨by any_layer, by brisk, by brisk, by brisk⟩
end Hidden128
