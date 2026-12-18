-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twinD of Protocol/Packed/Sharing. -/
import Dyadic.Twins.Seating
import Dyadic.Numbers
import Protocol.Packed.Sharing
noncomputable section
namespace Readable.Direct.Dy
open Readable.Model Model
twin_structureD Sharing
twinD sharedBy Sharing.onto Sharing.once Sharing.read Sharing.byPosition Sharing.foreign Sharing.total
def _root_.Readable.Direct.Dy.Sharing.seating.V [Setting] [M : Outline] (L : Sharing.V) : Seating.V :=
  { names := [card, span], rows := position, apart := [span], parts := 1, byPosition := Sharing.byPosition.V L
    back := backInSlot.V (Sharing.byPosition.V L), pastStart := notFixed.V >>= fun a => pure (Sharing.byPosition.V L a)
    total a := Sharing.total.V L (Tensor.summed.V a [pos]), telling := 1, once a := Sharing.once.V a tokens >>= fun y => pure y
    foreign tiles tile keys := Sharing.foreign.V L tiles tile keys >>= fun y => pure y
    received total s names told := if total then
      ∑ i ∈ Finset.range M.spans, L.listed [flat.V spans [names[0]!, s, i], names[1]!] * told names[0]! i else told names[0]! names[1]! }
@[denD] theorem _root_.Readable.Direct.Dy.Sharing.seating.den [Setting] [Outline] {ω} : den ω Sharing.seating Sharing.seating.V := fun _ _ L K h => by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, trivial⟩ <;> dsimp only [Sharing.seating, Sharing.seating.V, Seating.names, Seating.rows,
    Seating.apart, byPosition, Seating.pastStart, Seating.total, back, Seating.received, Seating.telling, Seating.once, Seating.foreign] <;> twinD
end Readable.Direct.Dy
