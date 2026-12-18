-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Data
import Consts.Texts.Copies
open KL KL.Dsl Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
noncomputable def rope : Value := (layer0.entry [0]).field "pos"
noncomputable def front := bare.families.flatMap (·.fields)
#lift spec contents layers rope front Z
theorem sixes : ∀ i < 8, ((layers.drop (6 * i)).take 6).all (even rope) := fun i h => by interval_cases i <;> clear h <;> quick
theorem evens : even rope (.node "model" (front ++ [("layers", .list layers)])) := even_model (by quick) (by
  rw [show layers = (List.range 8).flatMap fun i => (layers.drop (6 * i)).take 6 by kern]
  exact List.forall_mem_flatMap.2 fun i m => List.all_eq_true.1 (sixes i (List.mem_range.1 m)))
end Fastest
