-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem atSuper_eq : superParts = (given superParts atSuper) := placed (by brisk) (agrees_all (layered (by brisk) fun i _ => (show ∀ j, agrees superParts atSuper (mixedAt (j + 1)) = true by any_layer) i)) (by brisk)
theorem onceSuper : (given superParts atSuper).takes (has (given superParts atSuper) Super.Hybrid.family) Super.Hybrid.family.once = true := takes_all (layered (by brisk) (Later.succ (f := mixedAt) ⟨by any_layer, by brisk, by brisk, by brisk⟩))
end Hidden128
