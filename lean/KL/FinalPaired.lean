-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalPaired.lean: the texts of short and long bf16 on one frame state one model. -/
import KL.FinalFar
import KL.SaysPair
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
/-- **One model under two texts.** At the tensors of the long setup's weights, the program of the short text and that of the long text read the same numbers, and differ in the context and idle heads alone.
The two number formats stay two functions. -/
theorem pairedTextsStateOneModel [Intake] {short long : Setup} {pin texts text tokens} (read : long.Read pin texts (some text) tokens) (shortText : String) (oneFrame : short.layout.lineup.framed.core = long.layout.lineup.framed.core)
    (kinds : ¬short.layout.lineup.afar ∧ long.layout.lineup.afar) (weights : long.Weights) :
    ∃ a b numbers, (Says.programs short.schedules short.layout shortText).map (· weights.tensors) = [(a, .floats numbers)] ∧ (Says.programs long.schedules long.layout text).map (· weights.tensors) = [(b, .remote numbers)] ∧
      Says.OneModel a b numbers := by
  obtain ⟨b, m, F⟩ := weights.plain.2.2.1.1
  obtain ⟨P, k, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  refine Says.one_model (Proof.suits read fun _ _ m => by rw [m] at kinds; exact nomatch kinds.2) oneFrame kinds fun Q n => ?_
  replace m : P ∈ pair long.schedules long.layout := List.mem_of_getElem? k; have far := kinds.2
  simp only [pair, pairAt, Bridge.Setup.members] at m n
  revert far m n; generalize long.layout.lineup = U; cases U <;> rintro m n ⟨⟩
  exact (List.mem_singleton.1 n).trans (List.mem_singleton.1 m).symm ▸ F
end KL.Final
