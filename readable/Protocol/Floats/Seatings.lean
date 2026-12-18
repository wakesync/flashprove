-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Requests that share slots, in bf16 (spec/ENDS.md, section 5). -/
import Protocol.Floats.Shape
import Protocol.Floats.Field
import Protocol.Packed.Sharing
namespace Readable.Bfloat
open Model
variable [M : Bfloat]

/-- One of the layout's lists, which the batch has given. -/
def layoutList (x : Array ℕ → KL.Main.Given) : P Leaf := do
  let shape := [volume Readable.spans, M.spans]; let x := x (.replicate M.spans 0)
  require ((← get).laid.contains (shape, x)) "no layout"; return ⟨← listData true "layout" shape x, shape⟩
def layoutMap (x : Array ℕ → KL.Main.Given) : P Atom := do
  let listed ← layoutList x; let spans := Readable.spans
  Atom.numbered
    { name := "map", axes := spans ++ [spanAxis s!"entry{M.spans}"], kind := .map 3 fun i => listed [flat spans i, i[3]!] }
def inLimbs (a : Atom) : P Tensor := do
  evaluable ((a.parts.flatMap (·.expanded a.axes)).flatMap (·.factors))
  exactOn a.axes 448 (← asLimbs (← digitsOf (Tensor.array ⟨a.axes, a.parts⟩) 64 7 true) 7 0)
/-- The layers' constraints are exact, so they read the lists as they are, and foreign tiles as integers in 7 limbs. -/
@[reducible] def asListed (L : Sharing) : Seating :=
  { alone with byPosition := L.byPosition, foreign tiles tile keys := do inLimbs (← L.foreign tiles tile keys) }
/-- For the ends and for the layers. The digits of the layout are fed already. -/
def seatings : P (Seating × Seating) := do
  if !M.packed then return (alone, alone)
  let L ← sharedBy (← layoutList .first) pure
  pure (L.seating, asListed { L with first := ← layoutMap .first, depth := ← layoutMap .depth })
end Readable.Bfloat
