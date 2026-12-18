-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The setting of a class's function on requests of several chunks. -/
import Direct.MenuNear
import Direct.Twins.MenuFarEnds
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open KL.Reach (Deal room)
attribute [local instance] classReach superBounds
variable [Setting] [Booked] [Depth] [M : Outline] [Classy room] [Deal] (c : Ints.Cells) (H : Known)
/-- **The setting**, in the world in which the layers read the dealt rows as embedded ones. -/
structure FarScene : Prop where
  (far : Depth.far) (made : Depth.parted ∧ Depth.ints ∧ Depth.super ∧ Depth.kinds = [] ∧ Depth.blocks = 64) (checked : KL.Reach.checked c)
  (deep : layers = KL.Menu.layers ∧ 4 ∣ layers) (booked : AllBooked) (words : ∀ x, H x → PlainWording x)
  format : ∀ x, H x → (KL.Menu.body (KL.Reach.families c)).Format x.W.weights
  data : ∀ x, H x → Based ((KL.Menu.body (KL.Reach.families c)).data room) x.W
end Readable.Direct
