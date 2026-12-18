-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf1616K128K.Family
import Sets.Bf1616K128K.Shared
import Sets.Bf16.Root
import Direct.Restricted
import Floats.Weighs
open KL Readable
set_option maxRecDepth 100000
namespace Sets.Bf1616K128K
theorem named : let r := at' 0; r.root = some Bf16.rooted ∧ r.parts Bf16.rooted := ⟨rfl, by kern⟩
theorem supported : @Bfloat.supported (shape 0).toBfloat := by kern
theorem weighed : (at' 0).inputs.Weighed (shape 0).toBfloat := let _ := shape 0; let ⟨_, _, t, _⟩ := (long 0).texts; ⟨supported, _, t, rfl⟩
theorem weighs : (at' 0).Weighs (Bf16.at' 0) := ⟨weighed.same Bf16.weighed (by kern) rfl, rfl, (oneModel 0 (by decide)).1,
  by simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩⟩
theorem backed : family.Backed := ⟨nofun, nofun, fun i => (totals i).imp fun _ => .imp_right fun k => decide_eq_false (Nat.not_le.2 k)⟩
end Sets.Bf1616K128K
