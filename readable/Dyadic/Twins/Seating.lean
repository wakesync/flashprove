-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twinD of Protocol/Seating. -/
import Dyadic.RelationTwin
import Protocol.Seating
noncomputable section
namespace Readable.Direct.Dy
open Readable.Model Model
twin_structureD Seating
twinD backInSlot notFixed
def _root_.Readable.Direct.Dy.alone.V [Setting] [Outline] : Seating.V :=
  { names := [card], rows := position, apart := [], byPosition := id, pastStart := notFixed.V >>= fun a => pure a
    total a := pure (Tensor.summed.V a position), back := backInSlot.V id, received _ _ names told := told names[0]! 0
    telling := 1, once := pure, foreign _ _ _ := pure 0, parts := 1 }
@[denD] theorem _root_.Readable.Direct.Dy.alone.den [Setting] [Outline] {ω} : den ω alone alone.V := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, trivial⟩ <;> dsimp only [alone, alone.V, Seating.names, Seating.rows,
    Seating.apart, byPosition, Seating.pastStart, Seating.total, back, Seating.received, Seating.telling, Seating.once, Seating.foreign] <;> twinD
end Readable.Direct.Dy
