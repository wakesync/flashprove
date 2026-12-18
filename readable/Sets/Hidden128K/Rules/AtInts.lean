-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem atInts_eq : (intsParts D) = (given (intsParts D) atInts) := placed (by brisk) (agrees_all (layered (by brisk) fun i _ => three (p := fun i => agrees (intsParts D) atInts (Sized.onceAt i) = true) (by brisk) (by brisk) (by any_layer) i)) (by brisk)
theorem onceInts : (given (intsParts D) atInts).takes (has (given (intsParts D) atInts) Sized.family) Sized.family.once = true := takes_all (layered (by brisk) (Later.all (f := Sized.onceAt) ⟨by any_layer, by brisk, by brisk, by brisk⟩ (by brisk)))
end Hidden128
