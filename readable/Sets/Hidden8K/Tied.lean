-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Texts
import Sets.Hidden8K.Walk
import Sets.Hidden8K.Numbers
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.Hidden8K
theorem ties (lines : @Menu.narrowing Hidden8.P Hidden8.D = some Hidden8.lines) (met : @Menu.fulfilled Hidden8.P Hidden8.D) (ok : @Menu.ok Hidden8.P (@Menu.families Hidden8.P Hidden8.D)) (i) (h : i < count) : Room (x i) (Z i) (lineup i) (text i) false := by
  have a := (of_decide_eq_true (papers i h)).1; have e : (x i).read = read := read_eq; have s := Hidden8.stated (Hidden8.numbers.getD i default) (by clear * - h; revert i; decide)
  refine ⟨fun y => ?_, ⟨_, _, _, ofSpec parameters (key i), ofKeys i h⟩, by rw [e]; exact a, by rw [e]; exact ⟨(Hidden8.walk ⟨by clear * -; kern, by clear * -; kern⟩ lines).1, offered, keyed⟩, by interval_cases i; all_goals exact @Consts.Framed.Suits.suits Hidden8.P _ (Z _) _ s rfl met ok⟩
  interval_cases i; all_goals cases y
end Sets.Hidden8K
