-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Rules.Tables
import Sets.Hidden8K.Eq
import Sets.Hidden8K.Rules.Checked
import Sets.Hidden8K.Rules.Hosted
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden8
attribute [local instance] P D Depth.reach
theorem aloof : Menu.aloof D = true := aloof_of hosted_rules (only_body rfl (bodyOnce_eq ▸ hosted_once)) small_once small_data aside
theorem once_data (B q) : let E := ((lined D oneSlot).at B q).branch.onceData; (E.map (·.1)).Nodup ∧ Small E := by
  simp only [branch_data, more_data, List.append_nil]; exact ⟨by kern, small_once.append (ends_small _)⟩
theorem chosen : Shape.chosen P none = Shape.usual P := if_pos ⟨rfl, spec_eq⟩
theorem fulfilled : Menu.fulfilled D = true := near_fulfilled nofun Lone.checked apart tameInts
theorem served : (Lineup.menu P D).served = true := served_of fulfilled more_apart
theorem lines_eq {l} (h : line = l := by kern) : narrowing D = some l := h ▸ line_eq
theorem K1.suits : (Lineup.menu P D).suits ⟨8, 36, 32, true⟩ = true := suits_of ((if_neg nofun).mpr K1.checked) (by kern) line_eq
theorem K4.suits : (Lineup.menu P D).suits ⟨8, 6, 128, true⟩ = true := suits_of ((if_neg nofun).mpr K4.checked) (by kern) line_eq
theorem K8.suits : (Lineup.menu P D).suits ⟨8, 2, 256, true⟩ = true := suits_of ((if_neg nofun).mpr K8.checked) (by kern) line_eq
end Hidden8
