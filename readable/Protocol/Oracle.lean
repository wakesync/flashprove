-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Oracles over the prime (spec/PROTOCOL.md, section 4). -/
import Protocol.Transcript
namespace Readable
open KL List

/-- A Reed-Solomon code of n positions, of which t are opened. A row has `randomness` random coefficients, then `length` entries.
Its answers at the outside points leave out the first `padStart` coefficients; the other random ones are the pad. -/
structure Code where
  (n t randomness padStart length : ℕ)
  points : ℕ := 2
deriving Inhabited
namespace Code -- Radii and risks, which only requires and proofs read.
variable (c : Code)
/-- Johnson's bound on the agreement, and the margin over it at which a single fold is decoded. -/
def johnson (scale := 1) : ℕ := (scale ^ 2 * (c.randomness + c.length - 1) * c.n).sqrt
def margin : ℕ := (c.n - c.johnson) / 16384 + 2
/-- The radius that the positions test, and the code with the radius at which rows are decoded. -/
def tested : ℕ := c.n - if c.points = 2 then c.johnson 1025 / 1024 + 1 else c.johnson + 8 * c.margin
def decoded : KL.Code := ⟨c.n, c.randomness + c.length, if c.points = 2 then c.tested else c.n - (c.johnson + c.margin),
  if c.points = 2 then 1024 else c.johnson / (c.margin - 1) + 2, c.padStart⟩
def lap (rows : ℕ) : Lap := ⟨0, rows, c.tested, strayTop c.decoded.e c.tested * 5 / 4 + 1, 160⟩
def fits : Bool := c.padStart ≤ c.randomness ∧ 2 ≤ c.points ∧ lapsFit c.decoded (if c.points = 2 then [] else [c.lap 0])
/-- The risks of the outside points, of weights on so many rows, and of the positions. -/
def pointsRisk (rows : ℕ) : ℚ≥0 :=
  errOutside prime (4 * rows) c.decoded + if c.points = 2 then 0 else errReady prime 3 c.points c.decoded [c.lap rows]
def mixRisk (rows : ℕ) : ℚ≥0 := if c.points = 2 then errMix prime rows c.decoded else errLap prime c.decoded (c.lap rows)
def positionsRisk : ℚ≥0 := errSpots c.n c.tested c.t
end Code
/-- Rows under one root, with their answers on (point, row). -/
structure Oracle where
  code : Code
  rows : ℕ
  (word : Codeword) (answers points : Leaf)
deriving Inhabited
/-- The columns at t random positions on (t, row), and the powers (exponent, t) of the positions' points. -/
structure Columns where
  (positions values : Leaf)
  power : Ix → Ix → Ex
deriving Inhabited
/-- The rows first, first + 1, ... of an oracle enter its folded rows under these coins on (fold, row). -/
structure Block where
  (first count : ℕ)
  coins : Coin
deriving Inhabited

/-- Commits and draws the outside points, without work. -/
def commitWord (name : String) (code : Code) (rows : ℕ) (uniform := (0, 0)) : P (Codeword × Leaf) := do
  require code.fits "code"
  let word ← commit name code.n rows ⟨code.randomness + code.length, code.randomness, code.padStart, code.points, uniform⟩
  toss 0
  let k ← strings code.points (risk := code.pointsRisk rows)
  pure (word, ← made "outside points" k (if code.points > 2 then .many 3 code.points else .far 3))
/-- Every row lies in a block. -/
def Oracle.covered (o : Oracle) (blocks : List Block) : Bool :=
  (0 :: blocks.map fun b => b.first + b.count).all fun row => o.rows ≤ row ∨ blocks.any fun b => b.first = row ∧ 0 < b.count
/-- Commits, and hears the answers at the outside points. -/
def commitOracle (name : String) (code : Code) (rows : ℕ) : P Oracle := do
  let (word, points) ← commitWord name code rows
  let answers ← send "answers" [code.points, rows] (cover := .answers word points)
  pure { code, rows, word, answers, points := ← feed points }
/-- The author picks the code, and so many rows that each card's hold these arrays (places, words of a place) side by side.
A row of the oracle interleaves the cards' rows of one number. -/
def chooseCode (arrays : List (ℕ × ℕ)) : P (Code × ℕ) := do
  let [bits, t, points, rows] ← choice "code" | throw "code"
  let p ← parameters
  require (bits ≤ 32 ∧ t ≤ 1024 ∧ 2 ≤ rows ∧ rows < 2 ^ 17 ∧ points ∈ if p.folds = 1 then [5, 6] else [2]) "code"
  let randomness := roundUp (ceilDiv (t + 2) p.cards + ceilDiv points p.cards) 4
  let length := (arrays.map fun (places, width) => ceilDiv places rows * width).sum
  pure (⟨2 ^ bits, t, p.cards * randomness, p.cards * (randomness - ceilDiv points p.cards), p.cards * length, points⟩, rows)
/-- The work ahead of t positions of a code of rate k / n. They must have (1025 / 1024 x √rate)^t ≤ 2^-(128 - work). -/
def workForPositions (t k n : ℕ) : P Unit := do
  let bits := (← parameters).queryWork
  require ((1025 ^ 2 * k) ^ t * 4 ^ 128 ≤ (1024 ^ 2 * n) ^ t * 4 ^ bits) "too few positions"
  work bits
/-- Draws t positions for each oracle, in one toss. One far oracle is enough, so the largest risk serves all. -/
def positionsOf (oracles : List Oracle) : P (List Positions) := do
  let codes := oracles.map (·.code)
  for c in codes do workForPositions c.t (c.randomness + c.length) c.n
  let risks := (codes.map (·.positionsRisk)).foldr max 0 :: replicate codes.length 0
  let runs ← ((codes.map (·.t)).zip risks).mapM fun q => rawStrings q.1 q.2
  (codes.zip runs).mapM fun (c, k) => drawPositions k c.n c.t
/-- A circuit reads the positions' points, and the columns row by row. -/
def Oracle.columns (o : Oracle) (M values : Leaf) : P Columns := do
  let p ← parameters; let n := o.code.n; let t := o.code.t
  unless p.delegates do return ⟨M, values, fun e q => sum x < n; M [q, x] * domain.power e [x]⟩
  let points ← define "points" (arr q < t; sum x < n; M [q, x] * domain [x]) >>= (feed ·)
  discard (define "columns" (arr _one < 1, row < o.rows, q < t; values [q, row]) >>= (feed · values))
  pure ⟨M, values, fun e q => points.power e [q]⟩
def openEach (oracles : List Oracle) : P (List Columns) := do
  (oracles.zip (← positionsOf oracles)).mapM fun (o, M) => query o.word M >>= o.columns M.toLeaf
def openSealed (oracles : List Oracle) : P (List (Leaf × Sealed)) := do
  (oracles.zip (← positionsOf oracles)).mapM fun (o, M) => return (M.toLeaf, ← querySealed o.word M)
def Oracle.open (o : Oracle) : P Columns := return (← openEach [o]).head!

/-- Folded rows on (column, fold), from the cards' entries and random coefficients on (card, fold, i) in one sheet.
The cards' shares are interleaved, or else each card has a run. -/
def foldedRows (code : Code) (entries randomness : Secret) (interleaved := false) : Secret :=
  let part (first : ℕ) (x : Secret) (whole : List Ix → Ex) (column f : Ix) := let c := x.shape[0]!; let n := x.shape[2]!
    sum card < c, i < n; same column (first + if interleaved then c * i + card else n * card + i) * x.entry whole [card, f, i]
  ⟨entries.key, [code.randomness + code.length, entries.shape[1]!], fun whole is =>
    part 0 randomness whole is[0]! is[1]! + part code.randomness entries whole is[0]! is[1]!, 0⟩
/-- **The test of folded rows** w. Under coins on positions, outside points and folds, w's values there are the folds of the
columns and of the answers. The positions read the whole row, the outside points only pad and entries. -/
def Oracle.test (o : Oracle) (c : Columns) (blocks : List Block) (w : Secret) (onPosition onPoint rho : Coin) : P Unit := do
  let ⟨_, t, randomness, padStart, length, points⟩ := o.code
  for b in blocks do
    addKnown (-sum f < rho.size, j < b.count; rho f * b.coins (b.count * f + j) *
      ((sum q < t; onPosition q * c.values [q, b.first + j]) + sum x < points; onPoint x * o.answers [x, b.first + j]))
  let atPositions (e : Ix) := sum q < t; onPosition q * c.power e q
  let atPoints (e : Ix) := sum x < points; onPoint x * o.points.power e [x]
  for (first, n, weight) in [(randomness, length, atPositions + atPoints), (0, randomness, atPositions),
      (padStart, randomness - padStart, atPoints)] do
    let powers ← define "powers" (arr e < randomness + length; weight e)
    claim w fun w => sum f < rho.size, i < n; rho f * powers [first + i] * w [first + i, f]
end Readable
