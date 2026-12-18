-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.Classes
/-! The decoding rule of each published model class, read off the class. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Statements.Bridge
def listedRule (t : ℕ) : KL.Eval.Scored := ⟨2816, 128, 1024, 512, t, [some 0, some 4, some 8, some 16, some 32, some 64, none], [some 0, some 1, none]⟩
theorem rule_listed (c : Surface.ClassName) : ∃ t ∈ [256, 320], ∃ B ∈ (Surface.publishedClasses c).spec.blocks, ("score", (listedRule t).written) ∈ B.items := by
  cases c <;> decide +kernel
theorem levels_listed (c : Surface.ClassName) {D : KL.Eval.Scored} (one : ∀ D' : KL.Eval.Scored, D' = D ↔ ∃ B ∈ (Surface.publishedClasses c).spec.blocks, ∃ label, (label, D'.written) ∈ B.items) :
    some 0 ∈ D.sum_levels ∧ some 0 ∈ D.outlier_levels ∧ 256 ≤ D.max_temperature := by
  obtain ⟨t, a, B, b, m⟩ := rule_listed c
  obtain rfl := (one _).2 ⟨B, b, _, m⟩
  refine ⟨.head _, .head _, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at a; rcases a with rfl | rfl <;> decide
end Statements.Bridge
