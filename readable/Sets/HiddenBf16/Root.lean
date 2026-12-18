-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.HiddenBf16.Family
import Sets.HiddenBf16.Shared
import Emit.OpenTwins
open KL Readable
set_option maxRecDepth 100000
namespace Sets.HiddenBf16
def rooted : Rooted := (at' 0).root.get rfl
theorem named : let r := at' 0; r.root = some HiddenBf16.rooted ∧ r.parts HiddenBf16.rooted := ⟨rfl, by kern⟩
theorem roots (i) : (at' i).root = (at' 0).root ∧
    ∀ a ∈ ["twin", "root", "root-link"], (at' i).inputs.choices a = (at' 0).inputs.choices a := by
  fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩)
theorem weighs (i) : (at' i).Weighs (HiddenBf16.at' 0) := by
  have e := ((blends i).akin (HiddenBf16.blends 0) (by fin_cases i <;> rfl) (by fin_cases i <;> exact ⟨rfl, rfl⟩)).1
  refine ⟨?_, by fin_cases i <;> rfl, by have := (oneModel i i.2).1; fin_cases i <;> exact this,
    by fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩)⟩
  revert e; cases (at' i).inputs.texts <;> cases (HiddenBf16.at' 0).inputs.texts <;>
    simp +contextual [Except.map, Texts.committing, Texts.weighed]
end Sets.HiddenBf16
