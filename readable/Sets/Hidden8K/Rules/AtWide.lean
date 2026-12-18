-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden8
attribute [local instance] P D Depth.reach
theorem atWide_eq : broadParts = (given broadParts atWide) := placed (by brisk) (agrees_all (List.forall_mem_map.2 fun i _ => three (p := fun i => agrees broadParts atWide (Broad.onceAt i) = true) (by brisk) (by brisk) (by any_layer) i)) (by brisk)
theorem onceWide : (given broadParts atWide).takes (has (given broadParts atWide) Broad.family) Broad.family.once = true := takes_all (List.forall_mem_map.2 fun i m => Later.all (f := Broad.onceAt) ⟨by any_layer, by brisk, by brisk, by brisk⟩ (by brisk) i (List.mem_range.1 m))
end Hidden8
