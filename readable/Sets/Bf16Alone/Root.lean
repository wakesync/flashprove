-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16Alone.Family
import Floats.Weighs
open KL Readable
set_option maxRecDepth 100000
namespace Sets.Bf16Alone
def rooted : Rooted := (at' 0).root.get rfl
theorem named : let r := at' 0; r.root = some Bf16Alone.rooted ∧ r.parts Bf16Alone.rooted := ⟨rfl, by kern⟩
theorem roots (i) : (at' i).root = (at' 0).root ∧ ∀ a ∈ ["twin", "root", "root-link"], (at' i).inputs.choices a = (at' 0).inputs.choices a := by
  fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩)
theorem weighed : (at' 0).inputs.Weighed (floats 0) := let ⟨_, _, _, u⟩ := (owes.inputs 0).1; u.weighed
theorem weighs : (at' 0).Weighs (at' 0) := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
end Sets.Bf16Alone
