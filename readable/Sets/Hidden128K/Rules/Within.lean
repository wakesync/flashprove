-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem within_0 : (partOf D line 0).within = bodyWithin_0.flatten := (by brisk)
theorem within_1 : (partOf D line 1).within = bodyWithin_1.flatten := (halves 2048 8 (by brisk) (halves 2048 8 (by brisk) (by brisk)))
theorem within_2 : (partOf D line 2).within = bodyWithin_2.flatten := (halves 2048 8 (by brisk) (by brisk))
theorem absent_within : Reach.absent.once.within = bodyWithin_3.flatten := (Class.absent_within _).trans (appended 2 (by brisk) (filtered 1896 136 (by brisk) (filtered 1880 136 (by brisk) (filtered 1880 136 (by brisk) (filtered 1880 136 (by brisk) (filtered 1880 136 (by brisk) (by brisk)))))))
theorem within_3 : (partOf D line 3).within = bodyWithin_3.flatten := .trans (by kern) absent_within
theorem within_4 : (partOf D line 4).within = bodyWithin_4.flatten := (by brisk)
theorem part_5 : partOf D line 5 = ⟨bodyZero_5.flatten, [], bodyWithin_5.flatten⟩ := by brisk
theorem gated_eq : Cards.gated = gated := by brisk
end Hidden128
