-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Requests that share slots (spec/ENDS.md, section 5). -/
import Protocol.Seating
namespace Readable
open List Model
variable [M : Outline]

/-- A batch's **layout** lists for each span of a slot the first span of its request. first is 1 at (card, slot, span, that span),
and depth at (card, slot, span, the span's number in its request). Terms on these are deferred (Protocol/Large). -/
structure Sharing where
  (listed : Leaf) (first depth : Atom)
deriving Inhabited
def spans : Axes := [card, slot, span]
def spanAxis (name : String) := axis name M.spans
/-- The verifier makes one-hots of both digits of each entry. The maps are products of these. -/
def sharedBy (listed : Leaf) (feed : Leaf → W Leaf) : P Sharing := do
  let n := M.spans; let rows := volume spans; let high := ceilDiv n 8
  let upper ← feed (← define "digit of the layout" (arr s < rows, a < high; sum e < n, b < 8; same e (8 * a + b) * listed [s, e]))
  let lower ← feed (← define "digit of the layout" (arr s < rows, b < 8; sum e < n, a < high; same e (8 * a + b) * listed [s, e]))
  let map (isFirst : List Ix → Ix → Ex) : P Atom := do
    let entry (i : List Ix) := sum a < high, b < 8; isFirst i (8 * a + b) * upper [flat spans i, a] * lower [flat spans i, b]
    Atom.numbered { name := "map", axes := spans ++ [spanAxis s!"entry{n}"], bulk := 2 ^ 64, kind := .map 3 entry }
  pure ⟨listed, ← map fun i => same i[3]!, ← map fun i first => same i[2]! (first + i[3]!)⟩
def sharing : P Sharing := do sharedBy (← givenLayout [volume spans, M.spans] (.replicate M.spans 0)) (feed ·)
namespace Sharing
variable (L : Sharing)
def onto (map : Atom) (other : Axis) : Tensor := Tensor.rename map (map.axes.drop 3) [other]
/-- A public tensor that is made of the layout once for the batch. It stays one factor until the large factors close. -/
def once (a : Tensor) (axes : Axes) : P Atom := do
  require (a.reads = [] ∧ within a.axes axes) "a public tensor"
  (Atom.laid { name := "public", axes, kind := .pending, parts := a.terms, bulk := 2 ^ 64, lasting := true }).numbered
/-- A tensor on spans, read at the span that the map lists. -/
def read (map : Atom) (a : Tensor) : Tensor :=
  let other := spanAxis s!"listed_span{M.spans}"; (onto map other * a.rename [span] [other]).summed [other]
/-- A tensor on positions, read at each token's position in its own request. -/
def byPosition (a : Tensor) : Tensor := read L.depth a
/-- 1 at each request's first span. -/
def starts : P Atom := do
  let other := spanAxis "listed_span"
  once ((onto L.first other * (← mapOf [span] [other] (range M.spans))).summed [other]) spans
/-- 1 at the tiles whose keys lie before the request. The map leads from a tile to the spans of its queries and keys. -/
def foreign (tiles : Tensor) (tile : Axes) (keys : Axis) : P Atom := do
  let unseen := read L.first (← marking [span, keys] fun i => i % M.spans < i / M.spans)
  once ((tiles * unseen).summed [span, keys]) (card :: slot :: tile)
/-- At each span, the sum of a over the spans of its request. -/
def total (a : Tensor) : P Tensor := do
  let other := spanAxis "other_span"; let owner := spanAxis "listed_span"; let named := onto L.first owner
  let together : Tensor ← once ((named * named.rename [span] [other]).summed [owner]) (spans ++ [other])
  pure ((together * a.rename [span] [other]).summed [other])
/-- A request is numbered by its first span, and each span has a value. -/
@[reducible] def seating : Seating :=
  { names := [card, span], rows := position, apart := [span], byPosition := L.byPosition, back := backInSlot L.byPosition
    pastStart := return L.byPosition (← notFixed), total a := L.total (a.summed [pos])
    once a := return ← once a tokens, foreign tiles tile keys := return ← L.foreign tiles tile keys
    received total s names told := let c := names[0]!; let first := names[1]!
      if total then sum i < M.spans; L.listed [flat spans [c, s, i], first] * told c i else told c first }
end Sharing
end Readable
