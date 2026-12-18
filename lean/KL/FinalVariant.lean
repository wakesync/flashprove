-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalVariant.lean: the spec tells long bf16 from short. -/
import KL.DslTie
import KL.FinalMore
namespace KL.Final
open KL.Ends
open Dsl (Inputs bind_ok)
variable {files other : PublicFiles} {text text' : String} {inputs inputs' : Inputs}
/-- **The ending is the text's**: a key runs long bf16 just if the variant that the spec proves has rounded scores. -/
theorem specFixesTheEnding (tie : inputs.Ties files.schedules files.layout text) :
    files.ending ↔ ∃ model, inputs.read.families = [model] ∧ model.scheme = .bf16 ∧ (model.field "softmax").isWord "rounded_scores" := by
  have y := tie.walked.1
  generalize e : inputs.read.derives _ _ _ = z at y; obtain _ | ⟨⟨⟩⟩ := z; · cases y
  obtain ⟨U, walk, core, -⟩ := Dsl.Spec.derives_ok e
  have same : files.ending = U.afar := .trans (by unfold PublicFiles.ending; rcases files.layout.lineup with _ | _ | _ | _ | ⟨⟨_, _⟩⟩ | _ <;> rfl) (Lineup.core_framed core).2
  have long {model : Dsl.Model} (h : model.floats = .ok U) : U.afar = (model.field "softmax").isWord "rounded_scores" := by
    unfold Dsl.Model.floats at h; cases k : model.framed <;> rw [k] at h <;> cases h
    obtain ⟨_, -, k⟩ := bind_ok k; cases k
    show _ = model.gathered.long; generalize model.gathered = F; unfold Dsl.Floats.lineup; dsimp only; cases F.long <;> cases F.mix <;> rfl
  rw [same]; refine ⟨fun far => ?_, fun ⟨model, one, floats, word⟩ => ?_⟩
  · obtain ⟨model, one, -, ⟨-, _, -, rfl⟩ | ⟨a, b⟩⟩ | k := Dsl.Spec.walk_ok walk
    exacts [(nomatch far), ⟨model, one, a, long b ▸ far⟩, by obtain ⟨_, _, _, rfl, -⟩ := Dsl.Spec.framed_ok k; cases far]
  have plain : ¬inputs.read.folded := by simp [Dsl.Spec.folded, one, floats]
  simp only [Dsl.Spec.walk, one, floats, plain, reduceCtorEq, if_false, true_or, if_true] at walk
  obtain ⟨_, -, h⟩ := bind_ok walk; rw [long h]; exact word
/-- Keys of one model block, with one line «prove» and the same files, have one ending. -/
theorem oneVariant_oneEnding (tie : inputs.Ties files.schedules files.layout text) (tie' : inputs'.Ties other.schedules other.layout text')
    (same : inputs.spec.families = inputs'.spec.families ∧ inputs.spec.proves = inputs'.spec.proves ∧ inputs.contents = inputs'.contents) : files.ending = other.ending := by
  have : inputs.read.families = inputs'.read.families := by simp only [Inputs.read, Inputs.own, Dsl.Spec.inner, Dsl.Spec.resolved, Dsl.Spec.filled, same.1, same.2.1, same.2.2]
  rw [Bool.eq_iff_iff, specFixesTheEnding tie, specFixesTheEnding tie', this]
end KL.Final
