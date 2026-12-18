-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of Protocol/Seating. -/
import Direct.RelationTwin
import Protocol.Seating
noncomputable section
namespace Readable.Direct
open Model
twin_structure Seating
twin backInSlot notFixed
def _root_.Readable.alone.V [Setting] [Outline] : Seating.V :=
  { names := [card], rows := position, apart := [], byPosition := id, pastStart := notFixed.V >>= fun a => pure a
    total a := pure (Tensor.summed.V a position), back := backInSlot.V id, received _ _ names told := told names[0]! 0
    telling := 1, once := pure, foreign _ _ _ := pure 0, parts := 1 }
@[den] theorem _root_.Readable.alone.den [Setting] [Outline] {ω} : den ω alone alone.V := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, trivial⟩ <;> dsimp only [alone, alone.V, Seating.names, Seating.rows,
    Seating.apart, byPosition, Seating.pastStart, Seating.total, back, Seating.received, Seating.telling, Seating.once, Seating.foreign] <;> twin
end Readable.Direct
