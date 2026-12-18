-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalGuardOnto.lean: every safeguard in the format can be committed. -/
import KL.FinalMore
import KL.GuardOnto
namespace KL.Final
open KL.Klv KL.Bridge
/-- **All words and steps in the safeguard's format are those of some safeguard**, for layouts with one branch and no further settings that pass the test. No program runs this test. Without a question, the place of its first token still holds a number in the vocabulary. -/
theorem everySafeguardInTheFormat (setup : Setup) (stock : setup.further = none) (checked : guardOnto setup.schedules setup.layout = []) :
    ∃ one, pairAt setup.schedules setup.layout Ends.oneSlot = [one] ∧ ∀ tensors : Spec.Tensors, one.ends.Shaped tensors → 0 ≤ one.ends.number tensors 2 ∧ one.ends.number tensors 2 < one.ends.vocabulary →
      ∃ safeguard : setup.Safeguard, ∀ weights : setup.Weights, ∀ function ∈ weights.function, SameGuard function.ends (safeguard.tensors weights) tensors := by
  obtain ⟨B, e, k⟩ := guard_onto _ _ checked
  refine ⟨B, e, fun g form ask => ?_⟩
  obtain ⟨s, ⟨a, b⟩, same⟩ := k g form ask
  refine ⟨⟨s, a, by unfold PublicFiles.meaning; rw [stock]; exact b⟩, fun w _ m => same _ _ m⟩
end KL.Final
