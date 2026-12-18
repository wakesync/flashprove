-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem N16.partedFarPick (h : (given Reach.pickParts atFarPick).takes (has (given Reach.pickParts atFarPick) (@Reach.leaner _ ⟨16⟩)) (@Reach.leaner _ ⟨16⟩).once = true) : parted (given Reach.pickParts atFarPick) (@Reach.leaner _ ⟨16⟩) Reach.room = true := parted_of h (by brisk) (by any_layer) ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩ ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩ ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩
theorem N16.ok : Menu.ok (@Reach.families _ cells ⟨16⟩) = true := by brisk
theorem N16.apart : Menu.apart (@Reach.families _ cells ⟨16⟩) := by brisk
end Hidden128
