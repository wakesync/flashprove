-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How requests lie in the slots of a batch. -/
import Protocol.Relation
namespace Readable
open List Model

@[nospecialize] class Seating where
  /-- A request's number goes by its slot and names, and its rows lie on rows.
  A card tells a value for each slot and index of apart. -/
  (names rows apart : Axes)
  /-- A public tensor on positions, read at each token's position in its request; 0 at first rows, if these have a fixed token. -/
  (byPosition : Tensor → Tensor) (pastStart : P Tensor)
  /-- At a request's first row the sum over its rows; a tensor so many rows back in the request, and 0 ahead of its first row. -/
  (total : Tensor → P Tensor) (back : Tensor → ℕ → P Tensor)
  /-- The value of the request in this slot with these names, given the values told for the slot by card and index of apart.
  It is the total of its rows', or else that of its first row. -/
  received : (total : Bool) → (slot : Ix) → (names : List Ix) → (Ix → Ix → Ex) → Ex
  /-- 1 on the cards that tell bits; a public tensor on tokens as one factor; 1 at the tiles whose keys are another request's. -/
  (telling : Tensor := 1) (once : Tensor → P Tensor := pure) (foreign : Tensor → Axes → Axis → P Tensor := fun _ _ _ => pure 0)
  /-- A request takes so many slots. -/
  parts : ℕ := 1
export Seating (byPosition back)

variable [M : Outline]
def earlierAxes (axes : Axes) : Axes := axes.map fun x => axis s!"earlier_{x.name}" x.size
/-- The axis of size 1 only matches the planner. -/
def backInSlot (byPosition : Tensor → Tensor) (a : Tensor) (rows : ℕ) : P Tensor := do
  let lag := axis "lag1" 1; let earlier := earlierAxes position
  let pick ← mapOf (position ++ [lag]) earlier ((range positions).map (· - rows))
  pure ((pick * byPosition (← marking (position ++ [lag]) (rows ≤ ·)) * a.rename position earlier).summed (lag :: earlier))
def notFixed : P Atom := marking position fun i => i ≠ 0 ∨ M.terms.start.isNone
/-- Each request has a slot of a card to itself. -/
@[reducible] def alone : Seating :=
  { names := [card], rows := position, apart := [], byPosition := id, pastStart := return ← notFixed
    total a := pure (a.summed position), back := backInSlot id, received _ _ names told := told names[0]! 0 }
/-- Numbers of five words each, from the first on, in the line behind the probe's: threshold, count, the question, and
from number 3 + its length a classifier's prompt. -/
def Model.committedNumbers (on : Axis) (first : ℕ) : R Tensor := do
  let limb := axis "limb" 5; let line := ((← weight "safeguard/words" : Tensor).fix guardLines (layers + 1)).fix [probe] 0
  let pick ← mapOf [on, limb] channels (range' (5 * first) (5 * on.size))
  pure (((← numbers [limb] ((range 5).map fun i => 2 ^ (16 * i))) * pick * line).summed (limb :: channels))
end Readable
