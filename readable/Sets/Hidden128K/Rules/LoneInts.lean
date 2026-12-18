-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem Lone.fitsInts : Sized.fits Menu.lone = true := ranged (three (by brisk) (by brisk) (by any_layer))
theorem Lone.cutInts : Jobs (Ints.jobs Menu.lone) (Ints.marks ownInts) := by by_layers
theorem Lone.partedInts (h : (given (intsParts D) atInts).takes (has (given (intsParts D) atInts) Sized.family) Sized.family.once = true) : parted (given (intsParts D) atInts) Sized.family Menu.lone = true := parted_of h (by brisk) (by any_layer) ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩ ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩ ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩
end Hidden128
