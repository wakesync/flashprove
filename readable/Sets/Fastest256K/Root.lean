-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Family
import Sets.Fastest256K.Shared
import Sets.Fastest.Root
open KL Readable
set_option maxRecDepth 100000
namespace Sets.Fastest256K
theorem named : let r := at' 4; r.root = some Fastest.rooted ∧ r.parts Fastest.rooted := ⟨rfl, by kern⟩
theorem roots (i) : (at' i).root = (at' 4).root ∧ ∀ a ∈ ["twin", "root", "root-link"], (at' i).inputs.choices a = (at' 4).inputs.choices a := by
  fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩)
theorem shares : (at' 4).Shares (Fastest.at' 0) := ⟨⟨fits 4, Fastest.fits 0⟩, rfl, rfl, (oneModel 4 (by decide)).1⟩
end Sets.Fastest256K
