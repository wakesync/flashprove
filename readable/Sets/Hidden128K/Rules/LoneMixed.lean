-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem Lone.cutMixed : Jobs (Mixed.jobs Menu.lone) (Mixed.marks ownMixed) := ⟨by any_layer, by brisk, by lifted; slices 11 1, by lifted; slices 11 1⟩
theorem Lone.rest : ∀ i, Mixed.rest Menu.lone i = true := (three (by brisk) (by brisk) (by any_layer))
end Hidden128
