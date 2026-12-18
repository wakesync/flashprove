-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden8
attribute [local instance] P D Depth.reach
theorem K4.fitsWide : Broad.fits ⟨8, 6, 128, true⟩ = true := ranged (three (by brisk) (by brisk) (by any_layer))
theorem K4.cutWide : Jobs (Class.Wide.jobs ⟨8, 6, 128, true⟩) (Class.Wide.marks ownWide) := ⟨by any_layer, by brisk, by lifted; slices 8 1, by lifted; slices 8 1⟩
theorem K4.partedWide (h : (given broadParts atWide).takes (has (given broadParts atWide) Broad.family) Broad.family.once = true) : parted (given broadParts atWide) Broad.family ⟨8, 6, 128, true⟩ = true := parted_of h (by brisk) (by any_layer) ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩ ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩ ⟨takes_of (by brisk) (by lifted; slices 8 500), by brisk, by lifted; slices 6 4⟩
end Hidden8
