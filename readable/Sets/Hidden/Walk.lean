-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden.Serves0
import Sets.Hidden.Serves1
import Sets.Hidden.Serves2
import Sets.Hidden.Tests
open KL KL.Dsl KL.Narrow KL.Menu Consts Consts.Walked
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Hidden
/-- **The walk** of any spec with these families and require lines. -/
theorem walk {x : Dsl.Spec} (same : x.families = model.families ∧ x.requires = model.requires) (read : @narrowing P D = some lines) :
    x.walk = .ok lineup ∧ lineup.bare = lineup ∧ ∀ rows ∈ [1024], x.serves rows := by
  refine ⟨walk_class same (by kern) graded (fun s => ?_) plainly tests read, rfl, serves_eq same ▸ lengths⟩
  rw [show @Views.hosts (relined P s) Spec.dial = [hostAt P s 0, hostAt P s 1, hostAt P s 2] by kern]
  exact ⟨.cons ⟨_, serves0 s⟩ <| .cons ⟨_, serves1 s⟩ <| .cons ⟨_, serves2 s⟩ <| .nil, by kern⟩
end Hidden
