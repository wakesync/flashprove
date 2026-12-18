-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Requests of several chunks of 8,192 tokens in a class (functions/menu/FUNCTION.md; KL.Reach.Deal has the numbers).
A slot holds one chunk, and a card an early and a late one of a request. A row's keys lie in segments: those of its own chunk, and
*pieces* of two quarters of an earlier chunk. Each segment has its own top, and its totals join the row's under a weight. -/
import Protocol.Hiding.Kinds
import KL.ReachDeal
namespace Readable.Menu.Far
open List Model
open KL.Reach (Deal)
variable [M : Outline] [Deal]

def seat : Axes := [card, slot]
/-- By the index on (card, slot): the chunk's number in its request, and counted through all requests. -/
def chunk (i : ℕ) : ℕ := Deal.chunk (i / 2) (i % 2)
def counted : List ℕ := (range (volume seat)).map fun i => Deal.request (i / 2) * Deal.n + chunk i
def farFold := axis "far_fold" (M.spans / 4)
def equal (a b : Axis) : P Tensor := return ← marking [a, b] fun i => i / b.size = i % b.size
def identity (a b : Axis) : P Tensor := return ← mapOf [a] [b] (range a.size)

/-- The keys that one table of scores has on (row, fold, key). asked takes a tensor on rows to the segments, and back adds these
up for their rows. -/
structure Piece where
  (name : String) (asked back : Tensor → Tensor)
  /-- The rows of both segments, on (card, slot, fold). -/
  keys : Tensor → Tensor := id
/-- On each card a piece has the queries of one slot. Its segments take the place of the slots. -/
def pieces : P (List Piece) := do
  let holder := axis "holder" M.cards; let held := axis "held" 2; let half := 2 * farFold.size
  let halves ← [0, 1].mapM fun i => mapOf [slot, farFold] [span] (range' (half * i) half)
  (range Deal.pieces).mapM fun l => do
    let asks : Tensor ← marking seat fun i => Deal.asks l (i / 2) = i % 2
    let holds := (← mapOf [card] [holder] ((range M.cards).map fun a => Deal.cardOf (Deal.request a) (Deal.keys l a)) : Tensor) *
      (← marking [card, held] fun i => Deal.slotOf (Deal.keys l (i / 2)) = i % 2)
    pure ⟨s!"far{l}", fun a => (asks * a).summed [slot], (asks * ·.summed [slot]),
      fun a => (holds * halves[l % 2]! * a.rename seat [holder, held]).summed [holder, held, span]⟩
/-- A stored copy of keys or values. -/
def Piece.gathered (p : Piece) (m : View) (a : Tensor) (on : Axes) : P Tensor :=
  return ← stored s!"{p.name}/keys" (p.keys (a.rename [pos] [key])) ([card, m.slot, farFold, key] ++ on)
def down (a : Tensor) : Tensor := a.rename [span] [row]
def up (a : Tensor) : Tensor := (a.summed [farFold, key]).rename [row] [span]

def segmentFields (J : KL.Ten.Join) (past : ℕ) : List (String × ℕ) :=
  [("hot", J.weights.length), ("dead", 1), ("over", past), ("tops", 14), ("more", 13)]
/-- As in Long.joinedPiece. Returns by how many steps the top is lowered, and the weight. All is 0 where a row doesn't see it. -/
def lowered (J : KL.Ten.Join) (t : Grid) (seen : Tensor := 1) : R (Tensor × Tensor) := do
  let hot := (t "hot").bits
  t.zeroProduct (t "tops") (1 - hot.head!); t.zeroProduct (t "over") (1 - t "dead")
  rule (added hot + t "dead" - seen)
  pure (weighed ((range hot.length).map (↑)) hot + hot.length * t "dead" + t "over", weighed J.weights hot)
/-- A key at the top counts 2 ^ 14, and one within a step of it 1. There is such a key. -/
def marked (t : Grid) (marks : Tensor) (seen : Tensor := 1) : R Unit := rule (marks - (2 ^ 14 * t "tops" + t "more" + seen))
end Readable.Menu.Far
