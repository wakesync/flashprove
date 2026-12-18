-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The names in a layer with all kinds are distinct. -/
import Mixed.Layer
noncomputable section
namespace Readable.Direct.Dy.Mixed
open KL KL.Spec KL.Bf16
variable [M : Readable.Mixed] (i : ℕ)
@[reducible] def sizeless : Readable.Mixed := { Dy.sizeless with sizes := ⟨0, 0, 0, 0, 0, 0, 0⟩ }
set_option maxHeartbeats 4000000 in
theorem ranked_layer {n} : Ranked n (layerNames i) (3 * i + 4) := by
  have e : named i (tagsOf (@layerNames sizeless 0)) = layerNames i := by
    simp only [layerNames, attentionNames, attentionSites, routeNames, gatedNames, scanNames, stepNames, scanSites, manyNames, rankNames,
      rankSites, neuronSites, named, tagsOf, List.map_append, List.map_cons, List.flatMap_cons, List.tail]; rfl
  have := ranked (n := n) (i := i) (tagsOf (@layerNames sizeless 0)) 4 (by decide +kernel)
  rw [e] at this; exact this
end Readable.Direct.Dy.Mixed
