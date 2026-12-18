-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem atFarSuper_eq : Reach.superParts = (given Reach.superParts atFarSuper) := placed (by brisk) (agrees_all (layered (by brisk) fun i _ => (show ∀ j, agrees Reach.superParts atFarSuper (farAt (j + 1)) = true by any_layer) i)) (by brisk)
theorem onceFarSuper : (given Reach.superParts atFarSuper).takes (has (given Reach.superParts atFarSuper) (@Super.Hybrid.Far.family _ ⟨2⟩)) (@Super.Hybrid.Far.family _ ⟨2⟩).once = true := takes_all (layered (by brisk) (Later.succ (f := farAt) ⟨by any_layer, by brisk, by brisk, by brisk⟩))
end Hidden128
