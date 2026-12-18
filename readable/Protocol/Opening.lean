-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Openings (spec/PROTOCOL.md, section 4). There are three steps, with a sheet committed after each of the first two. -/
import Protocol.Stack
namespace Readable
open KL List

/-- The terms on rows wait for the rows' values. Each is (rows, weights on them). -/
def Opening.valued (x : Opening) (onCard : Ix → Ex) (b : (Ix → Ex) → Ex) (onRows : List (ℕ × (Ix → Ex))) : O Unit := do
  require (onRows.all (·.1 ≤ x.oracle.rows)) "rows"
  let x := { x with onCard, b, onRows }
  hint "row values" x; modify fun s => { s with promised := s.promised ++ [x] }
/-- Takes the terms on the entries, and on the squares in the rows that have any. Returns their weights on (card, row, column). -/
def Sheet.rowWeights (s : Sheet) : O (List Arr) := do
  let y ← s.state; let c ← cards; let n := y.columns
  let onRows (w : Arr) (rows : ℕ) := arr card < c, row < rows, i < n; w [card, n * row + i]
  let linear := onRows (← s.weights) y.oracle.rows
  let rows := max (ceilDiv (← reach y.all) n) (if y.maskedWeights = 2 then 2 ^ log2 y.oracle.rows / 2 + 1 else 0)
  if rows = 0 then pure [linear] else do pure [linear, onRows (← define "weights on" (← weightsOn y.all [c, rows * n] 2)) rows]
/-- Masked weights are a second operand (coef 1), of which the claim held the part that is known. -/
def rowSummand (maskedWeights : ℕ) (w : Arr) (power : ℕ) : Summand := let x := Summand.dense w power
  if power ≤ maskedWeights then { x with known := [], unknown := x.unknown ++ [([0, 1, 2], 1)] } else x
/-- A sum-check over (card, row, column) of weights x entries and weights x squares, which end at one point. -/
def reduceSheet (s : Sheet) (x : Opening) (masked : Option Secret) : O OpeningStep := do
  let y ← s.state; let c ← cards; let n := y.columns
  require (y.maskedWeights = 0 ∨ masked.any fun u => u.key = y.all.key ∧ u.shape.tail.prod ≤ y.size) "masked weights"
  let weights ← s.rowWeights
  hint "sheet operands" (y, weights)
  return ((weights.zipIdx 1).map (rowSummand y.maskedWeights).uncurry, fun left => do
    let r := left[0]!
    for (w, q) in (weights.zip left).take y.maskedWeights do
      addKnown (sum card < c, row < w.shape[1]!, i < n; q.coef 1 * q.eq 0 card * q.eq 1 row * q.eq 2 i * w [card, row, i])
    x.valued (r.eq 0) (fun e => sum i < n; r.eq 2 i * e i) (left.map fun q => (q.weights[1]!.size, (q.coef * q.eq 1 ·))))
/-- onPlace x onCard x (the words under onWord). The rows' rounds begin at first. -/
def Words.summand (w : Words) (cards first : ℕ) (t : WordTerm) : Summand :=
  let byCard := t.onPlace.shape.length - 1
  { byCard := true, dims := [⟨cards, 0⟩, ⟨w.rows, first⟩, ⟨w.run, 0⟩], unknown := [([0, 1, 2], 1)]
    known := (range byCard ++ [1, 2], fun is => t.onPlace (is.take byCard ++ [w.run * is[byCard]! + is[byCard + 1]!])) ::
      t.onCard.toList.map fun a => ([0], a) }
/-- A sum-check over (card, row, place in the row) for each term. All end with the same weights on cards and rows. -/
def reduceWords (all : List Words) (x : Opening) : O OpeningStep := do
  let c ← cards; let terms ← all.mapM fun w => return (← get).words[w.number]!.1.toList
  require (terms.all (· ≠ [])) "words without a term"
  let pairs := (all.zip terms).flatMap fun (w, ts) => ts.map (w, ·)
  hint "word operands" pairs
  return (pairs.map fun (w, t) => w.summand c ((all.map (log2 ·.run)).foldl max 0) t, fun left => do
    let pieces ← (all.zip (terms.zip ((terms.map length).splitLengths left))).mapM fun (w, ts, rs) => do
      let onWord ← define "weights on words" (arr j < w.width; total (ts.zipWith (fun t r => r.coef * t.onWord [j]) rs))
      pure fun e : Ix → Ex => sum i < w.run, j < w.width; rs[0]!.eq 2 i * onWord [j] * e (w.first + w.width * i + j)
    x.valued (left[0]!.eq 0) (fun e => total (pieces.map (· e))) [(x.oracle.rows, left[0]!.eq 1)])
/-- Room for the rows' values and, ahead of a single fold, for the rest, whose rows the cards share. -/
def startOpening (oracle : Oracle) (sheet : Sheet) : O Opening := do
  let p ← parameters; let values ← sheet.add [oracle.rows]
  if p.folds = 2 then return { oracle, values, rest := none }
  let n := ceilDiv oracle.rows p.cards; let area ← sheet.add [n, oracle.code.points]
  pure { oracle, values, rest := area.view [oracle.code.points, oracle.rows] fun a is =>
    sum card < p.cards, i < n; same is[1]! (n * card + i) * a [card, i, is[0]!] }

/-- **First step**, for all sheets and words that have all their terms, and all kept oracles that close. One move serves all, and
the rows' values go into this sheet. Returns what is left for masked weights by sheet and power, on (card, row, column), coef 1,
and then what is left of each summand beside. -/
def reduce (sheet : Sheet) (wordsOnly := false) (beside : List Summand := []) (masked : Option Secret := none) :
    O (List (List Reduced)) := do
  let (sheets, words, closing) ← modifyGet fun s =>
    let waits (x : Sheet) := wordsOnly || s.sheets[x.number]!.held > 0 ||
      ((s.pool.toList ++ s.spare.toList).any (·.sheet == x) || s.lasting.any (·.sheet = x.number))
    let (openSheets, sheets) := s.openSheets.partition waits
    let (words, openWords) := s.openWords.partition (·.2.all (s.words[·.number]!.2))
    ((sheets, words, s.closing), { s with openSheets, openWords, closing := [] })
  let handed ← sheets.mapM fun x => return decide ((← x.state).maskedWeights > 0)
  let numbers := (closing.map (·.stack)).eraseDups
  let steps := (← sheets.mapM fun x => do reduceSheet x (← startOpening (← x.state).oracle sheet) masked) ++
    (← words.mapM fun (o, all) => do reduceWords all (← startOpening o sheet)) ++
    (← numbers.mapM fun i => reduceStack i (closing.filter (·.stack = i)) sheet)
  hint "gather" (steps.map (·.1.length))
  if steps.isEmpty ∧ beside.isEmpty then return []
  let all := steps.map (·.1) ++ beside.map ([·])
  let left := (all.map length).splitLengths (← moveAlive numbers.length all.flatten).left
  for (step, own) in steps.zip left do step.2 own
  pure (((handed.zip left).filter (·.1)).map (·.2) ++ left.drop steps.length)
/-- The same, where no sheet may have masked weights. -/
def reducePlain (sheet : Sheet) (wordsOnly := false) : O Unit := do require (← reduce sheet wordsOnly).isEmpty "masked weights"

/-- **Second step.** The values are committed by now. Draws weights for the rows, whose folds go into this sheet. -/
def addFolds (sheet : Sheet) : O Unit := do
  layBits sheet
  let p ← parameters; let valued ← modifyGet fun s => (s.valued, { s with valued := [] })
  for x in valued do
    let code := x.oracle.code
    if p.folds = 1 then work (p.foldWork + (log2 valued.length - 2)) (pastOpenings := false)
    let mix ← coins (p.folds * x.oracle.rows) (apart := true) (code.mixRisk x.oracle.rows + degreeRisk 1)
    let entries ← sheet.add [p.folds, code.length / p.cards]
    let folded := foldedRows code entries (← sheet.add [p.folds, code.randomness / p.cards]) (interleaved := true)
    require (p.cards ∣ code.randomness) "shares"; hint "folds" (x.oracle, [Block.mk 0 x.oracle.rows mix], folded)
    modify fun s => { s with folded := s.folded ++ [{ x with mix, folded }] }
  for i in range (← get).stack.size do foldStack i sheet

def openColumns : O Unit := do
  let (opened, closed) := (← get).folded.partition (·.columns.isSome)
  for x in closed do fixed x.folded
  let columns ← openEach (closed.map (·.oracle))
  modify ({ · with folded := opened ++ closed.zipWith ({ · with columns := some · }) columns })
/-- The folds must give the folds of columns, answers and values. -/
def Opening.test (x : Opening) (onPosition onPoint rho : Coin) : P Unit := do
  let p ← parameters; let o := x.oracle; let n := o.code.randomness + o.code.length
  o.test x.columns.get! [⟨0, o.rows, x.mix⟩] x.folded onPosition onPoint rho
  let b ← define "weights on folds" <| arr e < n;
    sum card < p.cards; x.onCard card * x.b fun i => same e (o.code.randomness + p.cards * i + card)
  claim x.folded fun w => sum f < p.folds, e < n; rho f * b [e] * w [e, f]
  claim x.values fun v => -sum f < p.folds, row < o.rows, card < p.cards;
    rho f * x.mix (o.rows * f + row) * x.onCard card * v [card, row]
/-- And that of the rest. -/
def Opening.testRest (x : Opening) (rest : Secret) (rho early : Coin) : P Unit := do
  let o := x.oracle
  let powers ← define "powers" (arr e < o.code.padStart; sum z < o.code.points; early z * o.points.power e [z])
  claim x.folded fun w => sum e < o.code.padStart; rho * powers [e] * w [e, 0]
  claim rest fun a => -sum z < o.code.points, row < o.rows; early z * rho * x.mix row * a [z, row]
def Opening.finish (x : Opening) : P Unit := do
  let onPosition ← coins x.oracle.code.t; let onPoint ← coins x.oracle.code.points; let rho ← coins (← parameters).folds
  x.test onPosition onPoint rho
  for rest in x.rest do x.testRest rest rho (← coins x.oracle.code.points)
/-- **Third step.** The folds are committed by now. Opens columns and batches in the tests. -/
def openFolded : O Unit := do
  openColumns
  for i in range (← get).stack.size do testStack i
  for x in ← modifyGet fun s => (s.folded, { s with folded := [] }) do x.finish
  testBits
end Readable
