-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
import Sets.Hidden128K.Rules.ZeroA
import Sets.Hidden128K.Rules.ZeroB
import Sets.Hidden128K.Rules.Within
import Sets.Hidden128K.Rules.Line
import Sets.Hidden128K.Rules.Reach
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem part_0 : partOf D line 0 = ⟨bodyZero_0.flatten, [], bodyWithin_0.flatten⟩ := rules_eq zero_0 (by brisk) within_0
theorem part_1 : partOf D line 1 = ⟨bodyZero_1.flatten, [], bodyWithin_1.flatten⟩ := rules_eq zero_1 (by brisk) within_1
theorem part_2 : partOf D line 2 = ⟨bodyZero_2.flatten, [], bodyWithin_2.flatten⟩ := rules_eq zero_2 (by brisk) within_2
theorem part_3 : partOf D line 3 = ⟨bodyZero_3.flatten, [], bodyWithin_3.flatten⟩ := rules_eq zero_3 (by brisk) within_3
theorem part_4 : partOf D line 4 = ⟨bodyZero_4.flatten, [], bodyWithin_4.flatten⟩ := rules_eq zero_4 (by brisk) within_4
theorem bodyOnce_eq : ((body (families D)).narrowed (more D)).once = bodyOnce := by
  rw [once_parts line_eq rfl (by kern)]; show Rules.all [partOf D line 0, partOf D line 1, partOf D line 2, partOf D line 3, partOf D line 4, partOf D line 5] = _
  rw [part_0, part_1, part_2, part_3, part_4, part_5]; simp only [Rules.all, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.flatten_append]; kern
abbrev Ended (B q) := ((lined D oneSlot).at B q).once = ⟨endsZero, [], endsWithin⟩
theorem ended (n s p) : Ended ⟨1, n, s, p⟩ manner := by unfold Ended; kern
theorem once_eq {B q} (e : Ended B q) : ((lined D oneSlot).at B q).branch.once = once := by
  rw [branch_once, bodyOnce_eq, e]; rfl
theorem ungated_eq : Menu.ungated D = ungated := by rw [Menu.ungated, line_eq]; brisk
theorem shape_eq : Menu.shapes D = shape := by rw [Menu.shapes, Menu.loose, ungated_eq]; brisk
theorem laws_eq : (Menu.laws (families D)).more once = laws := by rw [Lots.Laws.more, absorber_eq]; brisk
theorem line_ok : (narrowing D).any (·.all (·.ok)) = true := by rw [line_eq]; brisk
theorem more_apart : (more D).apart (lineHonest D) = true := by
  obtain ⟨a, b, c⟩ := more_parts line_eq rfl (by kern); rw [Narrow.More.apart, a, b, c, part_4, part_5]; brisk
theorem more_data : (more D).data = [] := (more_parts line_eq rfl (by kern)).2.2.trans (by kern)
theorem within {laid} (h : axes.Lie laid) {B q} (e : Ended B q) : withinAxes laid ((lined D oneSlot).at B q).branch.once [] := once_eq e ▸ reach.within_axes h
theorem shapes_lie {laid} (h : axes.Lie laid) : Shapes.Lie (Menu.shapes D) laid := shape_eq ▸ fun (i, k, _) m => Axes.held h (on_frame (n := ⟨.weight, i, k⟩) (List.all_eq_true.1 shapes_held _ m))
end Hidden128
