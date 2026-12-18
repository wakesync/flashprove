-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The setting of a class's function on shared slots. -/
import Direct.MenuSchedule
import Direct.MenuFit
import Direct.MenuViews
import Direct.OutputShared
import Direct.Twins.MenuClass
import KL.MenuNarrow
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
variable [Setting] [Booked] [Depth] [M : Outline] (c : Ints.Cells) (B : Batch) [Classy B] (L : Starts) (H : Known)
@[reducible] def classReach : Menu.Reach := { Depth.reach with }
@[reducible] def packing : Packing := ⟨true⟩
attribute [local instance] classReach superBounds packing
/-- **The setting**: a frame that the text serves, its weights by name, and what is known of a model. -/
structure NearScene : Prop where
  (near : Depth.far = false) (made : Depth.parted ∧ Depth.ints ∧ Depth.super ∧ Depth.broad ∧ Depth.kinds = [] ∧ Depth.blocks = 64)
  (checked : KL.Menu.checked ⟨some c⟩ B) (served : KL.Menu.served ⟨some c⟩) (broad : B.broad) (slots : B = slotBatch) (admits : B.admits L)
  (deep : layers = KL.Menu.layers) (lines : embeddingLines = cutLines (2 ^ 18) 8 11) (booked : AllBooked) (words : ∀ x, H x → PlainWording x)
  format : ∀ x, H x → (KL.Menu.body (KL.Menu.families ⟨some c⟩)).Format x.W.weights
  data : ∀ x, H x → Based ((KL.Menu.body (KL.Menu.families ⟨some c⟩)).data B ++ B.layout L) x.W
  atOnce : Depth.atOnce = 16
end Readable.Direct
