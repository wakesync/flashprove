-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem reach : Axes.Reach axes once [] := by unfold axes once bodyZero bodyWithin; exact reach_of (by lifted; slices 3 16) (by lifted; slices 2 16)
theorem shapes_held : shape.all (fun (i, k, l) => onFrame axes0 axes1 axes2 ⟨.weight, i, k⟩ l) = true := by unfold shape; exact flat_all (by lifted; slices 3 16)
theorem hosted_once : bodyOnce.only (Spec.hosted ·.key) = true := by unfold bodyOnce bodyZero bodyWithin; exact only_of (by lifted; slices 3 16) (by lifted; slices 1 32)
theorem absorber_eq : Bridge.absorbers once = absorber := by brisk
end Hidden128
