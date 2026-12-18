-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem atFarPick_eq : Reach.pickParts = (given Reach.pickParts atFarPick) := placed (by brisk) (lean_agrees (K := Reach.superParts) (f := farAt) (by brisk) (by any_layer)) (by brisk)
theorem onceFarPick : (given Reach.pickParts atFarPick).takes (has (given Reach.pickParts atFarPick) (@Reach.leaner _ ⟨2⟩)) (@Reach.leaner _ ⟨2⟩).once = true := lean_takes (K := Reach.superParts) (f := farAt) (by brisk) ⟨by any_layer, by brisk, by brisk, by brisk⟩
end Hidden128
