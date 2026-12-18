-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms on the parity-check matrices, which are deferred and proved on the index (spec/PROTOCOL.md, section 10). -/
import Protocol.Planes
import Protocol.Last
namespace Readable
open KL List

/-- The term a x (the matrix, with signs on its rows) x W, with a on (side, card, column)
and W on (half, dealing, block, syndrome in it). -/
structure MatrixTerm where
  (A : Matrix) (a W : Leaf)
deriving Inhabited
structure IndexState where
  signs : Option (Sheet × Secret) := none
  deferred : Array MatrixTerm := #[]
  /-- The index's kept oracles, each with its first row. -/
  kept : List (ℕ × Indexed) := []
abbrev I := StateT IndexState O

/-- eq at the coins from first on, for n entries. -/
def eqFrom (r : List Coin) (first n : ℕ) : W Arr := eqArray ((r.drop first).take (log2 n)) n
/-- A kept oracle of the index, which is the third stack. -/
def keepInIndex (x : Indexed) : I Kept := do
  let some (first, _) := (← get).kept.find? (·.2 = x) | throw "not in the index"
  let s := (← getThe Oracles).stack[2]!; require (!s.tested) "the index is opened"
  pure (x.layout first (← cards) s.oracle.code.length s.width)

/-- The signs repeat along a card's columns with this period. -/
def period : ℕ := 2 * block
def newSigns : O (Sheet × Secret) := do
  let sheet ← newSheet "signs"; let signs ← sheet.add [period]
  hint "signs" signs; sheet.commit; sheet.hold; pure (sheet, signs)
/-- Commits the signs, ahead of the first stage. -/
def commitSigns : I Unit := do
  if (← get).signs.isNone then let signs ← newSigns; modify ({ · with signs })

/-! ## A stage -/
/-- Weights on the committed syndromes: on (half, dealing, block, syndrome in it), and by a syndrome's number on its side. -/
structure Zeta where
  (factors : Ix → Ix → Ix → Ix → Ex) (zeta : Leaf)
/-- For each dealing: its number, its first block and the blocks in a half. -/
def Matrix.halfBlocks (A : Matrix) : List (ℕ × ℕ × ℕ) :=
  ((starts A.sums).zip A.sums).mapIdx fun j (first, n) => (j, first / 16, n / 32)
def drawZeta (A : Matrix) (sides room : ℕ) : P Zeta := do
  let onHalf : Ix → Ex ← if sides = 1 then Coin.entry <$> coins 2 else pure 1
  let onDealing ← coins 3; let (onBlock, _) ← eqCoins A.blocks; let onEntry ← coins A.committed
  let factors (h j b l : Ix) := onHalf h * onDealing j * onBlock [b] * onEntry l
  pure ⟨factors, ← define "zeta" <| arr q < room; total (A.halfBlocks.map fun (j, first, n) =>
    sum h < 2 / sides, b < n, l < A.committed; same q (A.committed * (↑(first / sides) + n * h + b) + l) * factors h j b l)⟩
/-- What waits for the point at which u is read. -/
structure Owed where
  (A : Matrix) (W weight : Leaf)
deriving Inhabited
/-- Takes the terms (u A + weight x d) W, where W is onSide x zeta on the committed syndromes and the samples' weights z,
under coins, on the held ones. The offsets are d = 2 ^ (width - 1) - (the sum of A's rows) / 2.
A W is a masked part of u's weights. The caller owes all but the term of 2 ^ (width - 1), through deferOnIndex. -/
def batchInSums (A : Matrix) (sides : ℕ) (ζ : Zeta) (onSide onSample : Coin) (z weight : Leaf) : P Owed := do
  let v := A.committed; let held := 16 - v
  let onHeld (h j b l : Ix) := sum n < onSample.size; onSample n * z [n, 2 ^ log2 held * (j + 4 * (2 * b + h)) + l]
  let hashed ← define "weights on sums" <| arr o < A.syndromes / 16 * v; total (A.halfBlocks.map fun (_, first, n) =>
    let m := 2 * n * v / sides
    sum s < sides, i < m; same o (↑(first * v) + m * s + i) * onSide s * ζ.zeta [↑(first * v / sides) + i])
  let all ← define "weights on sums" <| arr o < A.syndromes;
    (sum b < A.syndromes / 16, l < v; same o (16 * b + l) * hashed [v * b + l]) + total (A.halfBlocks.map fun (j, first, n) =>
      sum h < 2, b < n, l < held; same o (16 * (first + n * h + b) + v + l) * onHeld h j b l)
  addKnown (sum o < A.syndromes; .number (2 ^ (A.width - 1)) * weight [] * all [o])
  pure ⟨A, ← define "zeta" (arr h < 2, j < 3, b < A.blocks, e < 16;
    (sum l < v; same e l * onSide h * ζ.factors h j b l) + sum l < held; same e (v + l) * onHeld h j b l), weight⟩
/-- Once u's sheet is reduced, a is the point's weights on the places less half the weight: (p - 1) / 2 is -1/2. -/
def deferOnIndex (x : Owed) (at' : PointOfU) : I Unit := do
  let c ← cards; let run := block / c
  let a ← define "a" <| arr side < at'.high.shape[0]!, card < c, column < x.A.places / c; .number ↑(prime / 2) * x.weight [] +
    sum b < at'.high.shape[1]!, i < run; same column (run * b + i) * at'.high [side, b] * at'.low [run * card + i]
  modify fun s => { s with deferred := s.deferred.push { x with a } }

/-! ## The end -/
/-- A product of so many unknown and some known arrays, on (card, axes). -/
def unknowns (count : ℕ) (shape : List ℕ) (known : List (List ℕ × (List Ix → Ex)) := []) : Summand :=
  { byCard := true, dims := stacked shape, known, unknown := replicate count (range shape.length, 1) }
/-- A gather at a point on (part, cell, entry) has one factor for each run of planes. These are the weights on the runs. -/
def Gather.weights (g : Gather) (coef : Ex) (r : Reduced) (part cell entry : ℕ) : W (List Arr) := do
  let onValue ← define "on values" (arr v < g.values; coef * eqAt (r.points[cell]!.drop g.bits.sum) 0 * r.eq entry v)
  let onDigits ← (g.bits.zip (starts g.bits)).mapM fun (n, first) => eqFrom r.points[cell]! first (2 ^ n)
  pure ((onValue : Arr) :: onDigits ++ [r.weights[part]!])
/-- 1 if the address a lies in half q of a cube: bit q of a is 1, or q = k and a is even. -/
def cubeHalves (k : ℕ) : W Leaf := define "halves" <| arr q < 16, a < 2 ^ k; total ((range (k + 1)).map fun (n : ℕ) =>
  sum u < 2 ^ (k - 1 - n % k), w < 2 ^ (n % k); same q n * same a (2 ^ (n % k + 1) * u + ↑(if n < k then 2 ^ n else 0 : ℕ) + w))

/-- One side of a matrix, with the number of its first tensor, and its terms after the sum-check over syndromes. -/
structure Side where
  (A : Matrix) (side first : ℕ) (terms : List (MatrixTerm × Reduced))
/-- A masked sum-check over the syndromes, of W x (a x signs x A), with the point y. -/
def overSyndromes (terms : List MatrixTerm) (signs : Secret) : O (List Reduced) := do
  let most := (terms.map (log2 ·.A.blocks)).foldl max 0
  hint "over syndromes" (terms, signs)
  let left := (← move (terms.map fun t =>
    { dims := [⟨2, 6 + most⟩, ⟨3, 4 + most⟩, ⟨2 ^ log2 t.A.blocks, 4⟩, ⟨16, 0⟩], unknown := replicate 2 (range 4, 1) })).left
  for (t, r) in terms.zip left do
    addKnown (sum h < 2, j < 3, b < t.A.blocks, e < 16; r.coef * r.eq 0 h * r.eq 1 j * r.eq 2 b * r.eq 3 e * t.W [h, j, b, e])
  pure left
/-- A masked sum-check over the places, of (the sum of all a) x signs x (A eq(y)), with the point y'. Left is A at (y', y). -/
def overSigns (sides : List Side) (signs : Secret) : O (List Reduced) := do
  let c ← cards; hint "over signs" (sides, signs)
  let left := (← move (sides.map fun s => unknowns 3 [c, s.A.places / c])).left
  for (s, r) in sides.zip left do
    let n := s.A.places / c
    let a ← define "A" (arr card < c, i < n; total (s.terms.map fun (t, x) => x.coef 1 * t.a [s.side, card, i]))
    addKnown (sum card < c, i < n; r.coef * r.eq 0 card * r.eq 1 i * a [card, i])
    let low ← eqFrom r.points[1]! 0 period; let high ← eqFrom r.points[1]! (log2 period) (n / period)
    let onPeriods ← define "on periods" (arr ; sum h < n / period; r.coef 1 * high [h])
    claim signs fun σ => sum card < c, i < period; onPeriods [] * r.eq 0 card * low [i] * σ [card, i]
  pure left
def Side.source (s : Side) (kind j c : ℕ) (parted : Reduced) (weights : List Arr) : Source :=
  ([kind, j, s.side, s.A.places, s.A.range, s.A.g, s.A.committed] ++ s.A.dealings.flatMap fun q => [q.1, q.2],
    (c, parted.eq 0) :: (s.A.places / c, parted.eq 1) :: weights.map fun w => (w.size, (w [·])))
/-- A bare sum-check over (card, cube, first sum) for each dealing: (the first sums of eq(y')) x (a factor for each run
of the second gather's planes). -/
def overFirstSums (planes : Kept) (sides : List (Side × Reduced)) : O (List Reduced) := do
  let c ← cards; let all := sides.flatMap fun (s, r) => (s.A.gathers c).zipIdx.map (s, r, ·)
  hint "over first sums" (planes, all)
  let weigh (s : Side) (r : Reduced) (mix : Gather) (j : ℕ) := let y := s.terms[0]!.2; mix.weights (r.coef 2 * y.eq 1 j) y 0 2 3
  let left := (← moveOpenly (all.map fun (_, _, g, _) => unknowns (1 + g.2.runs.length) [c, g.1.room, 16])
    (all.mapM fun (s, r, g, j) => return s.source 1 j c r (← weigh s r g.2 j))).left
  for ((s, before, (cube, mix), j), r) in all.zip left do
    let weights ← weigh s before mix j
    let onRow ← define "on planes" (arr row < mix.planes; onPlanes 0 weights r.coefs.tail row)
    planes.claim (s.first + 1 + j) (arr card < c, row < mix.planes; onRow [row] * r.eq 0 card)
      (← eqArray (r.points[2]! ++ r.points[1]!) (16 * cube.cells))
  pure left
/-- A bare sum-check over the places for each dealing: eq(y') x (a factor for each run of the first gather's planes).
Of dealing 0 all but the places' public signs is known; a column is (cube, its card, part of the address). -/
def overPlaces (planes : Kept) (sides : List (Side × Reduced × List Reduced)) : O Unit := do
  let c ← cards; let run := block / c
  let summands ← sides.mapM fun (s, _, before) => do
    let k := s.A.dealings[0]!.1; let r := before[0]!; let half ← cubeHalves k; let gathers := s.A.gathers c
    let onAddress ← define "on addresses" <| arr card < c, b < 2 ^ k / block, i < run;
      sum q < k + 1; r.coef * r.eq 2 q * half [q, block * b + run * card + i]
    let shape := [c, gathers[0]!.1.cells, c, 2 ^ k / block, run]
    pure (unknowns 2 shape [([1], r.weights[1]!), ([2], r.weights[0]!), ([0, 3, 4], onAddress)] ::
      gathers.tail.map fun (cube, _) => unknowns (1 + cube.runs.length) [c, s.A.places / c])
  hint "over places" (planes, sides)
  let left := (← moveOpenly summands.flatten (sides.flatMapM fun (s, parted, x) => return s.source 2 0 c parted [] ::
    (← [1, 2].mapM fun j => return s.source 3 j c parted (← (s.A.gathers c)[j]!.1.weights x[j]!.coef x[j]! 0 1 2)))).left
  for ((s, parted, before), own) in sides.zip (left.toChunks 3) do
    for r in own do
      let shape := r.weights.map (·.size)
      addKnown (.overAll shape fun is =>
        r.coef * product (is.mapIdx r.eq) * parted.eq 0 is[0]! * parted.eq 1 (digits (is.zip shape).tail))
    let terms ← ((s.A.gathers c).zip ((s.A.rows c).zip (before.zip own))).tail.mapM fun ((cube, _), first, x, r) =>
      return onPlanes first (← cube.weights x.coef x 0 1 2) r.coefs.tail
    let rows := (s.A.rows c).getLast!; let periods := s.A.places / c / period; let r := own[1]!
    let onRow ← define "on planes" (arr row < rows; same row 1 * own[0]!.coef 1 + total (terms.map (· row)))
    let low ← eqFrom r.points[1]! 0 period; let high ← eqFrom r.points[1]! (log2 period) periods
    planes.claim s.first (arr card < c, line < rows * periods;
      sum row < rows, h < periods; same line (periods * row + h) * onRow [row] * high [h] * r.eq 0 card) low

/-- Batches in that the signs square to 1. -/
def squareSigns (signs : Secret) : P Unit := do
  let c ← cards; let onCard ← coinsByCard []; let (onPlace, _) ← eqCoins period
  claim signs (power := 2) fun σ => sum card < c, i < period; onCard [card] * onPlace [i] * σ [card, i]
  addKnown (-sum card < c, i < period; onCard [card] * onPlace [i])
def sidesOf (used : List Matrix) (terms : List (MatrixTerm × Reduced)) : List Side :=
  (used.zipIdx.flatMap fun (A, i) => [0, 1].map fun side =>
    Side.mk A side (8 * i + 4 * side) (terms.filter fun (t, _) => t.A = A ∧ side < t.a.shape[0]!)).filter (!·.terms.isEmpty)
/-- Brings the terms to the planes. -/
def toPlanes (planes : Kept) (used : List Matrix) (terms : List MatrixTerm) (signs : Secret) : O Unit := do
  let sides := sidesOf used (terms.zip (← overSyndromes terms signs))
  let parted ← overSigns sides signs
  overPlaces planes (sides.zip (parted.zip ((← overFirstSums planes (sides.zip parted)).toChunks 3)))
  planes.close
/-- Behind the last stage. -/
def closeIndex : I Unit := do
  let some (sheet, signs) := (← get).signs | throw "no signs"
  let terms ← modifyGet fun s => (s.deferred.toList, { s with deferred := #[], signs := none })
  let used := bySize (terms.map (·.A))
  let planes ← keepInIndex (.planes used)
  squareSigns signs; toPlanes planes used terms signs; sheet.release
end Readable
