-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden8
attribute [local instance] P D Depth.reach
theorem hosted_layers : ∀ i, (layerOf (families D) Menu.lone i).only (Spec.hosted ·.key) = true := fun i => layer_only (three (p := fun i => (streamRules (families D) Menu.lone i :: (families D).map (·.rules Menu.lone i)).all (·.only (Spec.hosted ·.key)) = true) (by brisk) (by lifted; slices 3 1) (by lifted; hidden_number; slices 3 1) i)
theorem hosted_rules : ((laced D).rules farthest).only (Spec.hosted ·.key) = true := by
  rw [show (laced D).rules farthest = Menu.rules (families D) Menu.lone by kern]; exact only_all (layered (by brisk) fun i _ => hosted_layers i)
theorem small_once : Small (laced D).onceData := small_of (by small_data)
theorem small_data : Small ((laced D).data farthest) := small_of (by small_data)
theorem aside : Class.aside D = true := by brisk
theorem differ : 2 ≤ (Shape.usual P).length ∧ (Shape.usual P).Pairwise (Shape.differ (families D) · ·) := by brisk
end Hidden8
