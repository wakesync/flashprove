-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
import Sets.Hidden128K.Eq
import Sets.Hidden128K.Rules.Checked
import Sets.Hidden128K.Rules.Hosted
import Sets.Hidden128K.Rules.Bridged
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem aloof : Menu.aloof D = true := aloof_of hosted_rules (only_body rfl (bodyOnce_eq ▸ hosted_once)) small_once small_data aside
theorem once_data (B q) : let E := ((lined D oneSlot).at B q).branch.onceData; (E.map (·.1)).Nodup ∧ Small E := by
  simp only [branch_data, more_data, List.append_nil]; exact ⟨by kern, small_once.append (ends_small _)⟩
theorem chosen : Shape.chosen P none = Shape.usual P := if_pos ⟨rfl, spec_eq⟩
theorem fulfilled : Menu.fulfilled D = true := far_fulfilled rfl N16.reached absent_reads (by brisk) (bridged Lone.checked apart')
theorem served : (Lineup.menu P D).served = true := served_of fulfilled more_apart
theorem lines_eq {l} (h : line = l := by kern) : narrowing D = some l := h ▸ line_eq
theorem N2.suits : (Lineup.menu P D).suits ⟨1, 8, 512, false⟩ = true := suits_of ((if_pos rfl).mpr N2.reached) (by kern) line_eq
theorem N4.suits : (Lineup.menu P D).suits ⟨1, 4, 1024, false⟩ = true := suits_of ((if_pos rfl).mpr N4.reached) (by kern) line_eq
theorem N8.suits : (Lineup.menu P D).suits ⟨1, 2, 2048, false⟩ = true := suits_of ((if_pos rfl).mpr N8.reached) (by kern) line_eq
theorem N16.suits : (Lineup.menu P D).suits ⟨1, 1, 4096, false⟩ = true := suits_of ((if_pos rfl).mpr N16.reached) (by kern) line_eq
end Hidden128
