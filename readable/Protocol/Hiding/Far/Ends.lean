-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ends of requests of several chunks. These are spread over all cards (spec/LONG.md, section 11). -/
import Protocol.Hiding.Far.Integer
import Protocol.Hiding.Far.Hybrid
import Protocol.Hiding.Schedule
import Protocol.Long.Batch
namespace Readable.Menu.Far
open List Model
open KL.Reach (Deal)
variable [M : Outline] [Deal]

/-- Layout: how many pieces share a stage. -/
def farPieces : ℕ → List ℕ | 2 => [2] | 4 => [2, 2, 2] | 8 => [3, 3, 3, 3, 2] | _ => replicate 9 3 ++ [1, 2]
def request := axis "request" (volume seat / Deal.n)
def own := axis "request_span" (Deal.n * M.spans / M.cards)
@[reducible] def spread : Outline := { unbounded with slots := request.size, spans := own.size, spanAxes := [own] }
/-- One public map leads from a span of the ends to its card, slot and span in the layers. The family wide isn't served. -/
def ends : P Ends := do
  let other := cardAxis "seat_card"; let source := [card, request, own]
  let map : Tensor ← mapOf source [other, slot, span] <| (range (volume source)).map fun i =>
    let spans := i / volume source.tail * own.size + i % own.size
    counted.idxOf (i / own.size % request.size * Deal.n + spans / M.spans) * M.spans + spans % M.spans
  let there (a : Tensor) := ((map * a.rename [card] [other]).summed [other, slot, span]).rename [request] [slot (M := spread)]
  let back (a : Tensor) := (map.rename [card, other] [other, card] * a.rename [card, slot (M := spread)] [other, request]).summed
    [other, request, own]
  pure { outline := spread, turns := turns (M := spread) request.size, there, pieces := farPieces Deal.n
         storedThere a := stored "head/spread" (there a) (tokens (M := spread) ++ a.sized.drop 4)
         storedBack a := stored "dealt/embedded" (back a) (tokens ++ a.sized.drop 4)
         refused := [← view "start" "wide" "family"] }
/-- The families, the ends, how requests are seated there, and the bounds under which scans run. -/
def function [Reach] [Hybrid.Bounds] (exp : KL.Ints.Cells) : P (List Family × Ends × Seating × Hybrid.Bounds) := do
  require (Deal.n ∈ [2, 4, 8, 16] ∧ 4 ∣ layers ∧ M.terms.shut = 0 ∧ M.terms.rows = Deal.n * positions) "chunks"
  let C ← common alone; let pieces ← pieces
  pure ([← Integer.family (← heads exp pieces) C, ← Hybrid.family (← mixer) (← attention C pieces)], ← ends,
    ← Long.spread (M := spread), byGroups)
end Readable.Menu.Far
