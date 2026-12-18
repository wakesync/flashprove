-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Family
import Sets.Fastest.Shared
import Emit.TwinRoom
open KL Readable
set_option maxRecDepth 100000
namespace Sets.Fastest
def rooted : Rooted := (at' 0).root.get rfl
theorem named : let r := at' 0; r.root = some Fastest.rooted ∧ r.parts Fastest.rooted := ⟨rfl, by kern⟩
theorem roots (i) : (at' i).root = (at' 0).root ∧ ∀ a ∈ ["twin", "root", "root-link"], (at' i).inputs.choices a = (at' 0).inputs.choices a := by
  fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩)
theorem shares : (at' 0).Shares (Fastest.at' 0) := ⟨⟨fits 0, Fastest.fits 0⟩, rfl, rfl, (oneModel 0 (by decide)).1⟩
end Sets.Fastest
