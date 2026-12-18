-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem N4.own : @FarInts.owned ⟨4⟩ cells = ownFarInts4 := by brisk
theorem N4.fitsInts : ∀ i, @FarInts.fitsAt ⟨4⟩ cells i = true := (three (by brisk) (by brisk) (by any_layer))
theorem N4.cutInts : Jobs (@FarInts.jobs _ ⟨4⟩ cells) (FarInts.marks ownFarInts4) := ⟨by any_layer, by brisk, by lifted; slices 5 1, by lifted; slices 5 1⟩
theorem N4.partedFarInts (h : (given (Reach.intsParts cells) atFarInts).takes (has (given (Reach.intsParts cells) atFarInts) (@Reach.Int.family cells _ ⟨4⟩)) (@Reach.Int.family cells _ ⟨4⟩).once = true) : parted (given (Reach.intsParts cells) atFarInts) (@Reach.Int.family cells _ ⟨4⟩) Reach.room = true := parted_of h (by brisk) (by any_layer) ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩ ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩ ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩
end Hidden128
