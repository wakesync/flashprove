-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem hosted_layers : ∀ i, (layerOf (dealt D ⟨16⟩) Reach.room i).only ((Spec.hosted ·.key) ∘ Reach.renamed) = true := fun i => layer_only (three (p := fun i => (streamRules (dealt D ⟨16⟩) Reach.room i :: (dealt D ⟨16⟩).map (·.rules Reach.room i)).all (·.only ((Spec.hosted ·.key) ∘ Reach.renamed)) = true) (by brisk) (by lifted; slices 3 1) (by lifted; hidden_number; slices 3 1) i)
theorem hosted_rules : ((laced D).rules farthest).only (Spec.hosted ·.key) = true := by
  rw [show (laced D).rules farthest = (Reach.spread (body (families D)) fun _ => Reach.thinned (dealt D ⟨16⟩)).rules farthest by kern]
  exact only_all (headed (only_as (only_all (layered (by brisk) fun i _ => hosted_layers i))) (by brisk))
theorem small_once : Small (laced D).onceData := small_of (by small_data)
theorem small_data : Small ((laced D).data farthest) := small_of (by small_data)
theorem aside : Class.aside D = true := by brisk
theorem differ : 2 ≤ (Shape.usual P).length ∧ (Shape.usual P).Pairwise (Shape.differ (families D) · ·) := by brisk
end Hidden128
