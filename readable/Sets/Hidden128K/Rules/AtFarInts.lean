-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem atFarInts_eq : (Reach.intsParts cells) = (given (Reach.intsParts cells) atFarInts) := placed (by brisk) (agrees_all (headed (agrees_all (layered (by brisk) fun i _ => three (p := fun i => agrees (Reach.intsParts cells) atFarInts (@Sized.onceAt Reach.far (Reach.Int.dial cells) i) = true) (by brisk) (by brisk) (by any_layer) i)) (by brisk))) (by brisk)
theorem onceFarInts : (given (Reach.intsParts cells) atFarInts).takes (has (given (Reach.intsParts cells) atFarInts) (@Reach.Int.family cells _ ⟨2⟩)) (@Reach.Int.family cells _ ⟨2⟩).once = true := takes_all (headed (takes_all (layered (by brisk) (Later.all (f := @Sized.onceAt Reach.far (Reach.Int.dial cells)) ⟨by any_layer, by brisk, by brisk, by brisk⟩ (by brisk)))) (by brisk))
end Hidden128
