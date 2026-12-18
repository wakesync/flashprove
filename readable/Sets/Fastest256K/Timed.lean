-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The plans' words for clamps. -/
import Sets.Fastest256K.Keys
import Protocol.Long.Batch
open KL Readable Fastest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Fastest256K.timed {k} (m : k ∈ keys) (M : Model) (e : M.settings = { Z with layers := Z.layers.mapIdx (k.2.2.1.layers[·]!.block ·) }) : @Model.Long.timed M k.2.2.1 = true ∧ k.2.2.1.marking Z = true := by
  refine ⟨?_, List.all_eq_true.1 marking k m⟩
  have : keys.all fun k => @Model.Long.timed { M with settings := { Z with layers := Z.layers.mapIdx (k.2.2.1.layers[·]!.block ·) } } k.2.2.1 := by
    unfold Model.Long.timed; dsimp only; clear * -; kern
  exact (e ▸ List.all_eq_true.1 this k m :)
