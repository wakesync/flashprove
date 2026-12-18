-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Site
open KL KL.Menu KL.Menu.Afford Consts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden8
theorem kit_layers : (List.range (@layers P + 1)).all (@Kit.layer P kit (@families P D) laws) = true := by pieces 6 7
theorem kit_facts : kit.facts = base kit.maskAt (@families P D) [] few := by kern
theorem jobs_paid : jobs.all (@Kit.pays P kit P.budgets) = true := by pieces 37 10
theorem afforded : @Cards.Afforded P D laws [] line demands := fun _ => @Kit.met P _ _ _ _ _ _ _ _ _ _ kit_layers (by kern) kit_facts (by kern) jobs_paid
theorem dark : ∀ k ∈ ([] : List String), .leaf ⟨.weight, 0, k⟩ [.num 0] ∈ once.zero := by kern
end Hidden8
