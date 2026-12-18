-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Look-ups in the codes of q and k (functions/far/CALLS.md, "The link"; the planes are KL.Far.Code's). -/
import Protocol.Chain.Squares
namespace Readable.Chain
open List hiding span
open Model

/-- The n planes from first on are a one-hot, or all 0 in state 0. A *reading* is the weight w of each entry's state. -/
def reading (t : Grid) (first n : ℕ) (w : Ix → Ex) : P Atom := do
  let w ← define "on states" (arr state < n + 1; w state)
  let coefs ← define "coefficients" <|
    arr _form < 1, _chunk < 1, p < first + n + 1; same p 0 * w [0] + sum k < n; same p (↑(first + 1) + k) * (w [1 + k] - w [0])
  let words : Tensor ← knownOn [axis "form" 1, axis "plane" (first + n + 1)] fun i => coefs [0, 0, i[1]!]
  Atom.tagged { t.table with axes := t.axes, kind := .varying t 0 coefs, reads := [t.table.id], masks := t.masks
                             beside := [words.named "coefs"] }

/-- 1 where the index on these axes is n, as in Tensor.fix. -/
def _root_.Readable.Tensor.only (axes : Axes) (n : ℕ) : Tensor :=
  Atom.laid { id := 2 ^ 62 + n, name := "map", axes, kind := .map 0 fun is => same (flat axes is) n }
variable [M : Far]
abbrev code : KL.Far.Code := M.setting.code
/-- The same weights in every strip. -/
def byPosition (w : Leaf) (more : Axes := []) : P Tensor := (↑) <$> knownOn (position ++ more) fun is =>
  sum strip < strips, i < stripLength; same (flat position is) (stripLength * strip + i) * w (i :: is.drop position.length)
def rank := axis "state" (code.ranks + 1)
/-- 1 at the state of each entry's rank. -/
def states (t : Grid) : Tensor := let planes := (range' code.rank code.ranks).map (t.number [·])
  added (((1 - added planes) :: planes).mapIdx fun i a => Tensor.only [rank] i * a)
/-- A reading of the rank whose weights w(i, state) go by the position. Its claims move over positions and states. -/
def stepped (t : Grid) (w : Leaf) : P Tensor := do
  let states ← stored "states" (states t) (t.axes ++ [rank])
  stored "stepped" (((← byPosition w [rank]) * states).summed [rank]) t.axes
/-- Then the states under a weight of their own are a reading. -/
def readStates (x : Term) : P Term := do
  let (a, vs) := x.factors.head!
  let .form t _ := a.parts.head!.factors[1]!.1.kind | throw "no states"
  let (onState, others) := x.factors.tail.partition (vs.getLast! ∈ ·.2)
  require (a.axes = t.axes ++ [rank] ∧ a.parts == (states t).terms ∧ proper a.axes ∧ t.table.width = code.width) "no states"
  require (vs.Nodup ∧ onState.all (·.2.length = 1) ∧ (a.masks ++ t.masks).all (· = [])) "a weight ties the state"
  evaluable onState
  pure ⟨x.coef, (← reading t code.rank code.ranks fun i => TermOf.value ⟨1, onState⟩ [(vs.getLast!, i)], vs.dropLast) :: others⟩

/-- The look-up table is on the ranks and mantissas (high, low) of both sides. In the total program a rank has two digits. -/
def ranks (ofKey : Bool) : List ℕ := if !isTotal then [27] else if ofKey then [66, 4] else [68, 4]
/-- The rounded products of two mantissas by shift, under eq on the first. The verifier computes this itself. -/
def productsAt (high low : Arr) : P Leaf := do
  let n := if isTotal then 16 else 27
  let products ← dense [n + 1, 8, 16, 8, 16] ((range ((n + 1) * 2 ^ 14)).map fun i =>
    if i / 2 ^ 14 = n then 0 else KL.Far.rounded (i / 128 % 128) (i % 128) (i / 2 ^ 14))
  feed (← define "table at a point"
    (arr k < n + 1, h < 8, l < 16; sum a < 8, b < 16; high [a] * low [b] * products [k, a, b, h, l]))
/-- The table under eq on the query's side (KL.Far.linkData). The sum of the ranks gives the shift, and in the total program
products are whole from 277 on. -/
def tableAt (eq : List Arr) : P ((coef : Ex) → P Leaf) := do
  let (onRank, [high, low]) := eq.splitAt (eq.length - 2) | throw "table"
  let rows ← productsAt high low
  let a := ranks false; let b := ranks true; let n := rows.shape[0]! - 1; let first := if isTotal then 261 else 26
  let bySum (size : ℕ) (f : ℕ → ℕ) :=
    given "map" [a.prod * b.prod, size] (.pick (.ofFn (n := a.prod * b.prod) fun i => f (i / b.prod + i % b.prod)))
  let shift ← bySum (n + 1) fun k => if first ≤ k ∧ k < first + n then k - first else n
  let whole : Ix → List Ix → Ex ← if !isTotal then pure 0 else do
    let power ← bySum 260 (· - 276); let powers ← dense [260] (0 :: (range 259).map (2 ^ ·))
    let size ← dense [8, 16] ((range' 128 128).map (↑))
    pure fun i B => sum k < 260, h < 8, l < 16; power [i, k] * powers [k] * high [h] * low [l] * size [h, l] * size B
  pure fun coef => define "table at a point" ⟨b ++ [8, 16], fun js => .overAll a fun is =>
    let i := digits ((is ++ js).zip (a ++ b)); let B := js.drop b.length
    coef * product (onRank.zipWith (· [·]) is) * ((sum k < n + 1; shift [i, k] * rows (k :: B)) + whole i B)⟩

/-- Each entry's weight under eq on its rank, for a query under the weights of the coarse and of the fine score. -/
def rankAt (t : Grid) (query : Option OnPairs) (onRank : List Arr) : P Tensor :=
  let read (first n : ℕ) (w : Ix → Ex) : P Tensor := (↑) <$> reading t first n w
  match onRank with
  | [eq] => do
    let shifted (first : ℕ) := read code.rank code.ranks fun state => sum a < 27; same state (first + a) * eq [a]
    let some w := query | shifted 1
    stored "rank" ((← byPosition w.coarse) * (← shifted 8) + (← byPosition w.fine) * (← shifted 1)) t.axes
  | [up, down] => do
    let quarter ← given "map" [13, 4] (.pick (.ofFn (n := 13) (· % 4)))
    let above (first : ℕ) := read code.rank code.ranks fun state => sum a < up.size; same (first + state) a * up [a]
    let below (w : Ix → Ex) := read code.power code.powers fun state => sum d < 4; quarter [state, d] * w d
    let some w := query | stored "rank" ((← above 0) * (← below (down [·]))) t.axes
    let steps ← define "on states" <|
      arr i < stripLength, state < 66; sum rung < 65, a < up.size; same (rung + a) state * w.coarse [rung, i] * up [a]
    -- The fine score has 7 = 2 x 4 - 1 more ranks.
    let fine := (← above 1) * (← below (same · 0 * down [3])) +
      (← above 2) * (← below fun d => sum e < 4; same d (1 + e) * down [e])
    stored "rank" ((← stepped t steps) * (← below (down [·])) + (← byPosition w.fine) * fine) t.axes
  | _ => throw "ranks"
/-- The same, times its sign and eq on its mantissa. -/
def looked (t : Grid) (query : Option OnPairs) (eq : List Arr) : P Tensor := do
  let (onRank, [high, low]) := eq.splitAt (eq.length - 2) | throw "looked"
  let first := code.highs - 15
  let signed : Tensor ← reading t 0 code.highs fun state =>
    sum h < 8; (same state (first + h) - same state (↑(first + 8) + h)) * high [h]
  pure ((← rankAt t query onRank) * (← stored "mantissa" (signed * (← reading t code.low 15 (low [·]))) t.axes))
end Readable.Chain
