-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ends of requests that take several slots (spec/LONG.md, section 10). -/
import Protocol.Chain.Plan
import Protocol.Floats.Schedule
namespace Readable.Chain
open List hiding span
open Model hiding probed report judge piece
open Bfloat hiding judge piece
variable [M : Far]

/-- Rows count from a request's first part on, so a part's first rows read the last rows of the part before. -/
def seating : P Seating := do
  let here := [card, slot]; let other := [cardAxis "other_card", axis "other_slot" M.slots]; let n := volume here
  let between (f : ℕ → ℕ → Bool) : P (Tensor → Tensor) := do
    let related : Tensor ← marking (here ++ other) fun i => f seated[i / n]! seated[i % n]!
    pure fun a => (related * a.rename here other).summed other
  let starts : Tensor ← marking here (seated[·]! % parts = 0)
  let before ← between fun a b => a = b + 1 ∧ a % parts ≠ 0; let inRequest ← between (· / parts = · / parts)
  let back (a : Tensor) (rows : ℕ) : P Tensor := do
    let along ← backInSlot id a rows
    if rows = 0 then return along
    require (rows ≤ 32) "too far back"
    let first := axis "first1" 1; let last := axis "last1" 1; let earlier := earlierAxes [pos]
    let ending := (((← mapOf [last] [span] [M.spans - 1]) * a).summed [span]).rename [pos] earlier
    let reach ← marking ([first, pos, last] ++ earlier) fun i => 32 + i / 32 = i % 32 + rows
    pure (along + ((← mapOf [first] [span] [0]) * (reach * before ending).summed (last :: earlier)).summed [first])
  pure { names := [card], parts, rows := axis "part" parts :: position, apart := [], byPosition := (· * starts), telling := starts
         back, total a := pure (inRequest (a.summed position)), pastStart := throw "no clamps", received _ _ _ _ := 0 }

variable [Seating] (own : String → Own) (Y : Marked) (n : Normed)
/-! ## A turn of the head -/
def few := axis "head_slot" 1
def pieceSpan := axis "piece_span" (M.piece / 32)
def turns : ℕ := M.slots * positions / M.piece
/-- 1 where a span of the turn's piece is this span of a slot. -/
def inPiece (turn : ℕ) : P Atom := mapOf [few, pieceSpan] [slot, span] (range' (turn * pieceSpan.size) pieceSpan.size)
/-- As for short requests (Protocol/Floats/Ends), on a piece. The score words lack pad and spare.
Returns margins, noise, ceiling and score words, and what the clients check of the rows. -/
def judge (chosen : Grid) (next allClear : Tensor) (turn : ℕ) : X (List Grid × Output) := do
  let V := embeddingLines; let rows := [few, pieceSpan, pos]
  let picking : P (Tensor → Tensor) := do let pick ← inPiece turn; pure fun a => (pick * a).summed [slot, span]
  let s ← table "score" [] rows.dropLast [] [] pos (hashed := true)
    [("near", 12), ("room", 12), ("close", 1), ("far", 1), ("end", 1), ("noise", 15)]
  let clipped := s "near" + s "room" + (gapClip + 1 - halfNat) * s "end" - gapClip
  s.zeroProduct clipped clipped; s.zeroProduct (s "far") (s "room" + s "end")
  let noise ← noiseTable (M := { (inferInstance : Outline) with spanAxes := [pieceSpan] }) V few
  let (margin, ceiling, lead) ← margins n chosen allClear rows (← picking) s noise
  let told := ((← scores Y V 0 few s (← picking) next allClear lead).flatMap (·.parts)).drop 2
  pure ([margin, noise, ceiling, s], ⟨"number", turn, few, [card :: rows.tail, V], told⟩)
/-- G and K of each slot, with the table of pad and spare. -/
def totals (scores : List Grid) : X Output := do
  let pads ← table "pads" [] [slot, span] [] [] pos [("pad", 12), ("spare", 1)] (hashed := true)
  .mk "number" turns slot [position] <$> [("G", "near", "pad"), ("K", "far", "spare")].mapM fun (name, word, pad) =>
    return (name, 0, added (← scores.mapIdxM fun i s => return ((← inPiece i) * s word).summed [few, pieceSpan]) + pads pad)

/-! ## What clients are told
A request's mask is the total of the masks of its pieces and slots, and its value the total of what is sent for these. -/
/-- Terms of a reader's check, given its own arrays. -/
abbrev Share := (Own → Leaf) → Ex
/-- The sum of f over the cards whose slot has a part of the holder's request. -/
def inSlot (holder : String) : P ((slot : Ix) → (Own → Leaf) → ((card part : Ix) → Ex) → Ex) := do
  let has ← given "map" [seated.length, seated.length] (.pick seated.toArray)
  pure fun s read f => sum c < M.cards, r < requests, part < parts;
    has [M.slots * c + s, parts * r + part] * read (own holder) [r] * f c part
/-- Totals over a request, under the coins k. With the earlier shares, this makes the holder's check. -/
def tellTotals (x : Output) (k : Coin) (masks : Secret) (earlier : List Share) : F OwnCheck := do
  require (x.slots = slot) "totals"
  let sent ← tell (← x.combined k []) x.told masks; let at' ← inSlot own x.holder; let bits := x.holder = "reveal"
  pure <| .mk (own x.holder) 0 requests (if bits then k else default) fun read =>
    let mine : Ex := (sum r < requests; read (own x.holder) [r]) * total (x.parts.mapIdx fun i y => k i * read (own y.1) [])
    (if bits then 0 else mine) + total (earlier.map (· read)) - sum s < M.slots; at' s read fun c _ => sent [c, s]
/-- The bits lie in a request's first part. -/
def reveal (x : Output) : F OwnCheck := do
  let sealed ← x.seal (own x.holder).number; tellTotals own x (← x.draw).1 sealed []
/-- All masks are committed ahead of the first turn's coins, in sheets that stay open until the last is used. -/
def lastingMasks : O (List (Secret × Lasting)) := (replicate turns few ++ [slot]).mapIdxM fun i slots => do
  let x ← Output.seal ⟨"number", i, slots, [], []⟩ (own "number").number; let s ← getThe Oracles
  let some pool := (s.pool.toList ++ s.spare.toList).find? fun y : Pool => y.masks.key = x.key | throw "no masks"
  let y := ⟨pool.sheet.number, x.key, pool.used - x.shape.prod, x.shape.prod⟩
  modifyGet fun s => ((x, y), { s with lasting := y :: s.lasting })
def useMasks (x : Secret × Lasting) : O Secret := do
  require (x.2 ∈ (← get).lasting) "used masks"
  modifyGet fun s => (x.1, { s with lasting := { x.2 with size := 0 } :: s.lasting.filter (· ≠ x.2) })
def dropMasks : O Unit := modify ({ · with lasting := [] })
structure Told where
  (masks : List (Secret × Lasting) := []) (shares : List Share := []) (checks : List OwnCheck := [])
def combined (y : Output) (k : Coin) (vectors : List (List Coin)) : P Tensor := do
  let [onRow, onWord] ← (y.groups.zipWith zip vectors).mapM
    (·.foldlM (fun (w : Tensor) (a, v) => return w * (← vectorOn [a] v.entry)) 1) | throw "coins"
  let parts := y.parts.map fun (name, depth, a) => (name, 0, if depth = 1 then a else (onWord * a).summed embeddingLines)
  pure ((onRow * (← { y with groups := [], parts }.combined k [])).summed [pieceSpan, pos])
/-- Each card sends its piece's mask plus a combination of the rows, under the turn's own coins and one for the card.
The last turn's toss also has the coins of the totals. -/
def Told.piece (x : Told) (y : Output) (totals : List Output) : F Told := do
  let steps := positions / M.piece; let turn := x.shares.length
  require (turn < turns ∧ !x.masks.isEmpty ∧ totals.length = (turn + 1) / turns ∧ y.first = turn ∧ y.slots = few ∧
    y.parts.all fun (_, depth, a) => within a.axes (few :: (y.groups.take depth).flatten)) "a piece"
  let (k, vectors@((onCard :: onRows) :: onWords)) ← y.draw | throw "coins"
  let value ← combined y k vectors
  let last ← totals.mapM fun z => return (z, ← coins z.parts.length (risk := degreeRisk (requests * (42 + verdicts))))
  let sent ← tell value y.told (← useMasks x.masks[turn]!); let at' ← inSlot own "number"
  let shares := x.shares.cons fun read => at' ↑(turn / steps) read fun c part => -sent [c, 0] + onCard c *
    total (y.parts.mapIdx fun i (name, depth, _) => k i *
      weighedBy (((y.groups.modifyHead tail).zip (onRows :: onWords)).take depth) fun is =>
        read (own name) (is.modifyHead (positions * part + ↑(turn % steps * M.piece) + ·)))
  let [(z, k)] := last | pure { x with shares }
  let check ← tellTotals own z k (← useMasks x.masks[turns]!) shares
  dropMasks; pure { checks := x.checks ++ [check] }
/-- What a stage tells behind root A: at first the bits, then a piece, and at last the totals. -/
def Told.step (x : Told) (outputs : List Output) : F Told := do
  let (bits, rest) := outputs.partition (·.holder = "reveal")
  let x ← bits.foldlM (init := x) fun x y => do
    require (x.masks.isEmpty ∧ x.checks.isEmpty ∧ y.first = 0) "bits"
    pure { checks := [← reveal own y], masks := ← lastingMasks own }
  rest.head?.elim (pure x) (x.piece own · rest.tail)
def Told.all (x : Told) : P (List OwnCheck) := do require (x.checks.length = 2) "not all is told"; pure x.checks
end Readable.Chain
