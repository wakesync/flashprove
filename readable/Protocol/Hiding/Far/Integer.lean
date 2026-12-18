-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Attention of the family ints on requests of several chunks (KL.Reach.Int). Only layers of the kind far see earlier chunks. -/
import Protocol.Hiding.Far.Deal
import Protocol.Hiding.Integer
import KL.ReachJoin
namespace Readable.Menu.Far
open List Model Integer Site
open KL.Reach (Deal)
open KL.Reach.Int (halving)
variable [M : Outline] [Reach] [Deal]

def heat := axis "heat" 32
def segment := axis "seg" 4
/-- The factor on queries that don't turn, a word by the chunk of position + 1. -/
def warmth : P Tensor := do
  let warm : Tensor ← told "model/ints/warm" [heat]
  let byChunk (more : ℕ) : P Tensor :=
    return ((← mapOf seat [heat] ((range (volume seat)).map (chunk · + more))) * warm).summed [heat]
  pure ((← marking position (· + 1 ≠ positions)) * (← byChunk 0) + (← marking position (· + 1 = positions)) * (← byChunk 1))
/-- A piece's words and scores. scored gets its top, the keys, the table and the gap; sums adds up keys. -/
def joined (x : Site) (exp : KL.Ints.Cells) (p : Piece) (parts : Axes) (seen top : Tensor) (keys : R (Tensor × Tensor))
    (scores : R Grid) (scored : Tensor → Tensor → Grid → Tensor → R Unit) (sums : Tensor → Tensor) : R Totals := do
  let H := parts ++ x.query :: x.heads; let tops ← x.words s!"{p.name}/tops" H (segmentFields halving (34 - exp.cell))
  let (steps, weight) ← lowered halving tops seen
  let top ← x.store s!"{p.name}/top" (p.asked top - 2 ^ (exp.cell + 1) * steps) H
  let (keys, values) ← keys; let t ← scores; let (gap, coarse, fine) ← cells t exp; scored top keys t gap
  let weights : Tensor ← stored "P" ((← stored "coarse" coarse) * (← stored "fine" fine))
  marked tops (sums (2 ^ 14 * t "top" + (t "code").bits.getLast!)) seen
  pure (p.back (tops "tops"), p.back (weight * (← x.store s!"{p.name}/total" (sums weights) H)),
    p.back (weight * (← x.store s!"{p.name}/mix" (sums (weights * values)) (parts ++ x.queries))))
/-- Past the first chunk, a row sees its own chunk in four segments. Rows that see only one have m in larger steps. -/
def heads (exp : KL.Ints.Cells) (earlier : List Piece) : P (Site → Tensor → R Tensor) := do
  require (exp.direct ∧ exp.rule.length ≤ exp.size + exp.pins ∧ exp.coarse ≠ [] ∧ exp.high ≠ []) "the cells of exp"
  let starts (i : ℕ) := chunk (i / positions) = 0 ∧ i % positions = 0
  let first : Tensor ← marking tokens (starts ·); let notFirst : Tensor ← marking tokens (¬starts ·); let warmth ← warmth
  let own (i : ℕ) := if chunk (i / M.spans) = 0 then 0 else i % M.spans / farFold.size
  let part : Tensor ← marking (seat ++ [keySpan, segment]) fun i => own (i / 4) = i % 4
  let seen : Tensor ← marking [card, slot, span, segment] fun i => own (i / 4) ≥ i % 4
  let beyond : Tensor ← marking [card, slot, span] (own · > 0); let late : Tensor ← marking seat (chunk · > 0)
  return fun x input => do
    let (cos, sin, still) ← turning x; let far ← x.kind "far"; let boost ← x.word "boost"
    let ((q, k, v), _) ← { x with first, notFirst }.project input (cos + still) sin 24 (fun _ y => pure y)
      (2 ^ 11 * cos + still * warmth, 2 ^ 11 * sin, 35) |>.run []
    let sums ← x.rowWords (Deal.n * positions) 5 27; let top ← x.store "row_top" (sums "top" - bound) (x.query :: x.heads)
    let asKey (a : Tensor) := a.rename position [keySpan, key]; let parted := x.tiles * part
    let near ← joined x exp { name := "near", asked := id, back := (·.summed [segment]) } [segment] seen top
      (pure (asKey k, asKey v)) (x.scoreTable "scores" fold (cellFields exp 36))
      (sums := fun a => (parted * a).summed [row, fold, keySpan, key]) fun top k t gap => do
        let under := (parted * top).summed [span, keySpan, segment]; let last := (t "gap").bits.getLast!
        t.rule (under - x.later * under - boost * (x.tiles * q * k).summed (span :: keySpan :: pair :: coordinate) -
          (gap - (2 ^ 35 + bound + 2 ^ exp.cell * exp.units.length + 1) * last))
        t.rule (last - x.later)
    let all := near :: (← earlier.mapM fun p => joined far exp p [] 1 top
      (return (← p.gathered far.m k x.keys, ← p.gathered far.m v x.keys))
      (far.scoreTable s!"{p.name}/scores" farFold (cellFields exp 35)) (sums := up) fun top k t gap =>
        t.rule (down top - boost * (down (p.asked q) * k).summed (pair :: coordinate) - gap))
    x.average sums (added (all.map (·.1)), added (all.map (·.2.1)), added (all.map (·.2.2)))
      (32 - 31 * (far.m.on * late + (1 - far.m.on) * beyond)) 27
end Readable.Menu.Far
