-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberRoadBf16.lean: each member of a spec in bf16 has tensors in its key's format. -/
import KL.MemberLays
import KL.MemberBf16Road
import KL.FinalSpec
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
theorem Proof.laysBf16 [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Dsl.Inputs} (tie : x.Ties setup.schedules setup.layout text) (blank : pairBlank setup.schedules setup.layout = [])
    (road : setup.layout.lineup matches .exact .. | .far .. | .hybrid ..) : ∀ P ∈ pair setup.schedules setup.layout, ∃ s : Shapes, (∀ laid, withinAxes laid P.branch.once (setsOf setup.schedules setup.layout) → s.Lie laid) ∧ Eval.Lays x.read P.branch.Format (fun _ => True) s := by
  refine fun P m => ⟨_, fun _ => Shapes.of_lie, fun M member => ?_⟩
  have s := (Proof.suitsSome read).resolve_right (by revert road; unfold Says.Menu.suits; cases setup.layout.lineup <;> simp)
  have d := tie.walked.1; revert d; cases d : Dsl.Spec.derives .. <;> rintro ⟨⟩
  obtain ⟨V, a, e, -⟩ := Dsl.Spec.derives_ok d
  obtain ⟨model, one, -, ⟨-, S, -, rfl⟩ | ⟨-, k⟩⟩ | k := Dsl.Spec.walk_ok a
  · revert road e; cases setup.layout.lineup <;> simp [Lineup.bare, Lineup.stripped, Lineup.core, Lineup.computing]
  swap; · obtain ⟨_, _, _, rfl, -⟩ := Dsl.Spec.framed_ok k; revert road e; cases setup.layout.lineup <;> simp [Lineup.bare, Lineup.stripped, Lineup.core, Lineup.computing]
  obtain ⟨w, f, h⟩ := Eval.Bf16.lays_floats one k e blank (of_decide_eq_true s).2.2 m member
  refine ⟨w, ⟨f.1, f.2, trivial⟩, fun w' F u _ => ?_⟩; obtain ⟨N, n, y⟩ := h w' F u
  refine ⟨.bf16 N, ?_, y⟩; unfold Dsl.Spec.opened; rw [a]
  revert n; cases V <;> intro n <;> first | cases n; done | exact congrArg (Option.map _) n
end KL.Final
