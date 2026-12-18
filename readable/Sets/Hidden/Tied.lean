-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden.Texts
import Sets.Hidden.Walk
import Sets.Hidden.Numbers
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.Hidden
theorem ties (lines : @Menu.narrowing _root_.Hidden.P _root_.Hidden.D = some _root_.Hidden.lines) (met : @Menu.fulfilled _root_.Hidden.P _root_.Hidden.D) (ok : @Menu.ok _root_.Hidden.P (@Menu.families _root_.Hidden.P _root_.Hidden.D)) (i) (h : i < count) : Room (x i) (Z i) (lineup i) (text i) false := by
  have a := (of_decide_eq_true (papers i h)).1; have e : (x i).read = read := read_eq; have s := _root_.Hidden.stated (_root_.Hidden.numbers.getD i default) (by clear * - h; revert i; decide)
  refine ⟨fun y => ?_, ⟨_, _, _, ofSpec parameters (key i), ofKeys i h⟩, by rw [e]; exact a, by rw [e]; exact ⟨(_root_.Hidden.walk ⟨by clear * -; kern, by clear * -; kern⟩ lines).1, offered, keyed⟩, by interval_cases i; all_goals exact @Consts.Framed.Suits.suits _root_.Hidden.P _ (Z _) _ s rfl met ok⟩
  interval_cases i; all_goals cases y
end Sets.Hidden
