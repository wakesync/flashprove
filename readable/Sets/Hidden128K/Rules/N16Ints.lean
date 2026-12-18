-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem N16.own : @FarInts.owned ⟨16⟩ cells = ownFarInts16 := by brisk
theorem N16.fitsInts : ∀ i, @FarInts.fitsAt ⟨16⟩ cells i = true := (three (by brisk) (by brisk) (by any_layer))
theorem N16.cutInts : Jobs (@FarInts.jobs _ ⟨16⟩ cells) (FarInts.marks ownFarInts16) := ⟨by any_layer, by brisk, by lifted; slices 5 1, by lifted; slices 5 1⟩
theorem N16.partedFarInts (h : (given (Reach.intsParts cells) atFarInts).takes (has (given (Reach.intsParts cells) atFarInts) (@Reach.Int.family cells _ ⟨16⟩)) (@Reach.Int.family cells _ ⟨16⟩).once = true) : parted (given (Reach.intsParts cells) atFarInts) (@Reach.Int.family cells _ ⟨16⟩) Reach.room = true := parted_of h (by brisk) (by any_layer) ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩ ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩ ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩
end Hidden128
