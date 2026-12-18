-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Tensor
import Direct.Twins.Layout
import Protocol.Hiding.Tiles
noncomputable section
namespace Readable.Direct
twin TermOf.weights
instance : Plain Tiled := {}
instance : Plain Readable.Tree := {}
def _root_.Readable.laidClass.V [Setting] [Outline] (p oracles) := let x := laidClass p oracles; (x.1, x.2.1, x.2.2.plain)
@[den] theorem _root_.Readable.laidClass.den [Setting] [Outline] {ω} : den ω laidClass laidClass.V := fun _ _ _ _ h _ _ _ _ g => by
  cases h; cases den_eq g; exact ⟨rfl, den_refl .., Kept.den_plain rfl⟩
twin_page Protocol.Hiding.Tiles
end Readable.Direct
