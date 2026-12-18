-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberRoadTen.lean: KL/MemberTenRoad for the files of a setup that is tied to the spec. -/
import KL.MemberLays
import KL.MemberTenRoad
import KL.DslWalkFloatsOk
import KL.FinalSpec
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
theorem Proof.laysTen [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Dsl.Inputs} (tie : x.Ties setup.schedules setup.layout text) (blank : pairBlank setup.schedules setup.layout = [])
    (road : setup.layout.lineup matches .ten _ | .every ..) : ∀ P ∈ pair setup.schedules setup.layout, ∃ s : Shapes, (∀ laid, withinAxes laid P.branch.once (setsOf setup.schedules setup.layout) → s.Lie laid) ∧ Eval.Lays x.read P.branch.Format (fun _ => True) s := fun P m => by
  obtain ⟨⟨⟩, h⟩ := Option.isSome_iff_exists.1 tie.walked.1; obtain ⟨U, walk, key, -⟩ := Dsl.Spec.derives_ok ((fun {y : Except String Unit} (h : y.toOption = some ()) => show y = .ok () by cases y <;> cases h; rfl) h)
  have ten : U.core matches .ten _ := by rw [← key]; revert road; cases setup.layout.lineup <;> simp [Lineup.bare, Lineup.core]
  obtain ⟨model, one, -, ⟨-, S, walked, rfl⟩ | ⟨-, k⟩⟩ | k := Dsl.Spec.walk_ok walk; rotate_left
  · obtain ⟨F, -, rfl⟩ := Dsl.Model.floats_ok k; revert ten; unfold Dsl.Floats.lineup; dsimp only; cases F.long <;> cases F.mix <;> simp [Lineup.core]
  · obtain ⟨_, _, _, rfl, -⟩ := Dsl.Spec.framed_ok k; cases ten
  obtain ⟨s, lie, all⟩ := Eval.Transformer.lays_ten road one walked key (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 blank).1)).1).1 P m
  refine ⟨s, (lie · _), fun M y => ?_⟩
  obtain ⟨w, ⟨a, b, c⟩, d⟩ := all M y
  exact ⟨w, ⟨a, b, trivial⟩, fun w' _ _ t => let ⟨N, e, z⟩ := d w' (t c); ⟨_, by rw [Dsl.Spec.opened_ten one walk, e]; rfl, z⟩⟩
end KL.Final
