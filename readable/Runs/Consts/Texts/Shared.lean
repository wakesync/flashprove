-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Keys on one commitment to weights have one written form. -/
import Consts.Texts.Copies
namespace Texts
open KL KL.Bridge KL.Ends
def OneModel (U U' : Lineup) (q q' : Terms) (text text' : String) : Prop := drawing q.toManner U = drawing q'.toManner U' ∧ Dsl.modelText text = Dsl.modelText text'
theorem OneModel.reading {L L' : Setup} {q q' text text'} (h : OneModel L.lineup L'.lineup q q' text text') (laid : L.bytes .weight = L'.bytes .weight) (c rows tail n s s') :
    L.reading false c rows tail n q.toManner s = L'.reading false c rows tail n q'.toManner s' := by
  simp only [Setup.reading, Bool.false_eq_true, if_false, h.1, laid]
end Texts
