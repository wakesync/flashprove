-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 6 of a stage: the rows, lanes and cards fold to u, one word a place (spec/PROTOCOL.md, section 7). -/
import Protocol.Rows
namespace Readable
open List

/-- The terms ofQ x λ Q λ + ofL x λ l, and the samples of the held syndromes that ride along. -/
structure OneRow where
  (lambda : Leaf) (ofQ ofL : Ex)
  /-- The samples' weights eq(z, .) on (block, half, dealing, held syndrome), and their points on lanes and cards, by round. -/
  (weights : Leaf) (points : List Leaf)
  /-- What was sent for (sample, corner) and its masks, the corners' weights, and the slopes' masks on (round, sample). -/
  (sent : Leaf) (masks : Secret) (onCorner : Arr) (pads : Secret)
/-- One toss gives c and c', and for each of n samples g coins z on held syndromes and a point ρ with k coordinates. -/
def drawSamples (rows n g k : ℕ) : P (Coin × List Coin × List Coin) := do
  require (k ≤ 11 ∧ g ≤ 30 ∧ rows ≤ 2 ^ 20) "samples"
  let c ← coins (2 * rows) (risk := degreeRisk 2)
  pure (c, ← point (n * g) (apart := true), ← point (n * k) (apart := true))
/-- λ(X₀, X₁) is multilinear with the corners a + b, a - b, c, c'. -/
def lambdaAt (x : TwoRows) (c : Coin) (onCorner : Arr) : P Leaf := do
  let rows := x.a.size
  let two ← define "two rows" (arr h < 2, i < rows; same h 0 * x.a [i] + same h 1 * x.b [i])
  let M ← define "sum and difference" (arr h < 2, i < rows; two [0, i] + (same h 0 - same h 1) * two [1, i])
  let corners ← define "corners" (arr j < 4, i < rows; sum h < 2; same j h * M [h, i] + same j (2 + h) * c (rows * h + i))
  define "lambda" (arr i < rows; sum j < 4; onCorner [j] * corners [j, i])
def weighSamples (n held k : ℕ) (z ρ : List Coin) : P (Leaf × List Leaf) := do
  let weights ← (range n).mapM fun j => eqArray ((z.drop (log2 held * j)).take (log2 held)) held
  pure (← define "weights of samples" (arr j < n, o < held; total (weights.mapIdx fun i w => same j i * w [o])),
    ← (range k).mapM fun a => define "points of samples" (arr j < n; total ((range n).map fun i : ℕ => same j i * ρ[k * i + a]!)))
/-- A round may also make false samples true, with degree e + 1. No stage allows over e = 4973 errors (Matrix.g). -/
def lineRisk : ℚ≥0 := degreeRisk 4974
/-- Q is symmetric, so a Q b + a l is the sum over the corners of s λ Q λ + s' λ l. λ Q λ counts as one operand of degree 2,
so the rounds have degree 3. -/
def overCorners (masks : Secret) : P (List Reduced) := do
  let s ← constants [fraction 1 4, -fraction 1 4, 0, 0]; let s' ← constants [fraction 1 2, fraction 1 2, 0, 0]
  let summand (s : Leaf) : Summand := { dims := stacked [4], known := [([0], s)], unknown := [([0], 1)] }
  return (← sumcheck ⟨2, 3, 3, 3⟩ [summand s, summand s'] masks (← parameters).lanesWork (risk := lineRisk)).left
/-- The prover sends each corner's k + 6 samples under masks, and a sum-check over the corners leaves one λ. -/
def oneRow (x : TwoRows) (A : Matrix) (k : ℕ) : O OneRow := do
  let n := k + 6; let held := 2 ^ log2 (16 - A.committed) * 4 * (2 * A.blocks)
  let cornerMasks ← masks [n, 4]; let pads ← masks [k, n]
  let (c, z, ρ) ← drawSamples x.a.size n (log2 held) k
  hint "samples" (x, held, k, c, z, ρ, cornerMasks)
  let sent ← send "samples" [4 * n]
  let m ← masks [Degrees.masks ⟨2, 3, 3, 3⟩]; hint "corners" (x, c)
  let [r, r'] ← overCorners m | throw "corners"
  let (weights, points) ← weighSamples n held k z ρ
  pure { lambda := ← lambdaAt x c r.weights.head!, ofQ := r.coef, ofL := r'.coef, weights, points
         sent, masks := cornerMasks, onCorner := r.weights.head!, pads }

/-- Both terms are sums over f = λ X, of f^2 and of f under weights, and gain one coef. These rounds bind the lane
(two high bits, three low bits) and the card of a side, and keep the places. Each also sends every sample's slope. -/
def laneRounds (x : OneRow) (cardsOfSide : ℕ) (masks : Secret) : P Outcome := do
  let squares : Summand := { dims := [⟨4, 0⟩, ⟨8, 2⟩, ⟨cardsOfSide, 5⟩], kept := true, unknown := [([0, 1, 2], 2)] }
  sumcheck ⟨x.points.length, 2, 2, 2⟩ [squares] masks (← parameters).lanesWork x.weights.shape.head! lineRisk
def bindLanes (x : OneRow) (cardsOfSide : ℕ) : O Outcome := do
  let m ← masks [Degrees.masks ⟨x.points.length, 2, 2, 2⟩]; hint "lanes" x; laneRounds x cardsOfSide m
/-- Takes on minus the samples at the point of the fold, under coins. The caller owes their value in terms of u. -/
def minusSamples (x : OneRow) (lanes : Outcome) : P Coin := do
  let n := x.weights.shape.head!; let coin ← coins n (apart := true)
  addKnown (-sum j < n, i < 4; coin j * x.onCorner [i] * x.sent [4 * j + i])
  claim x.masks fun m => sum j < n, i < 4; coin j * x.onCorner [i] * m [j, i]
  for (a : ℕ) in range x.points.length do
    let weight (j : Ix) := coin j * (lanes.point[a]! - x.points[a]! [j])
    addKnown (-sum j < n; weight j * lanes.messages[a]! [2 + j])
    claim x.pads fun m => sum j < n; weight j * m [a, j]
  pure coin

/-- The sum of e over a table's words of u: side, chunk, a (which runs on to whole blocks), and the word's index. -/
def Folded.overWords (f : Folded) (t : Placed) (e : (side j1 j2 a : Ix) → List Ix → Ex) : Ex :=
  let c := f.u.shape.head!; let run := block / c
  sum side < f.sides, j1 < t.J1, j2 < t.J2, b < t.blocks, card < c, i < run;
    e side j1 j2 (block * b + run * card + i) [card, side, t.blockAt j1 j2 b, i]
/-- The terms of a table's G and totals move to u and its squares. -/
def Folded.weighGram (f : Folded) (t : Placed) (onSquares onTotals : Ex) : P Unit := do
  claim f.u (fun u => f.overWords t fun _ _ _ _ i => onSquares * u i) 2
    (upTo := ((f.sides - 1) * f.u.shape[2]! + t.first / block + t.chunks * t.blocks) * f.u.shape[3]!)
  claim f.u fun u => f.overWords t fun _ _ _ _ i => onTotals * u i
def RowValues.overLanes (z : RowValues) (lanes : Reduced) (a : Ix) : Ex :=
  sum high < 4, low < 8; lanes.eq 0 high * lanes.eq 1 low * z.weight a (8 * high + low)
/-- What is left of a table's terms on u: onChunk(side, j1, j2) x (onChain x the chain's masked weights + early(a)). -/
structure LeftOnU where
  (onChunk : Ix → Ix → Ix → Ex) (onChain : Ex) (early : Arr)
/-- The terms on row values move to u, but for the chain's and, in hurried tables, those that close a late claim. -/
def Folded.weighValues (f : Folded) (rowValues : List (List RowValues)) (x : TwoRows) (y : OneRow) (lanes : Reduced)
    (hurried : List ℕ) : P (List LeftOnU) := (f.tables.zip (rowValues.zip x.onValues)).mapM fun (t, zs, r) => do
  let onChunk (side j1 j2 : Ix) := sum card < f.onCard.size;
    lanes.coef * f.onCard [card] * y.ofL * r.coef * r.eq 0 (f.onCard.size * side + card) * r.eq 2 j1 * r.eq 3 j2
  let overLanes (early : Bool) := arr a < t.A; total (zs.mapIdx fun i z =>
    if (z.late && t.id ∈ hurried) = early then r.eq 1 ↑(1 + i) * z.overLanes lanes a else 0)
  let onA ← define "weights on a" (overLanes false)
  let place (side j1 a j2 : Ix) := digits [(side, f.sides), (j1, t.J1), (a, t.A), (j2, t.J2)]
  let onPlace ← define "weights on u" <| arr p < f.sides * t.places;
    sum side < f.sides, j1 < t.J1, a < t.A, j2 < t.J2; same p (place side j1 a j2) * onChunk side j1 j2 * onA [a]
  claim f.u fun u => f.overWords t fun side j1 j2 wide i => sum a < t.A; same a wide * onPlace [place side j1 a j2] * u i
  pure ⟨onChunk, r.eq 1 0, overLanes true⟩
/-- Batches in that u is 0 at the numbers without a place: in the spare blocks at the end, and behind each chunk's last place. -/
def Folded.absent (f : Folded) : P Unit := do
  let [c, _, blocks, run] := f.u.shape | throw "u"
  let used := (f.tables.map fun t => t.chunks * t.blocks).sum; let ragged := f.tables.filter (·.A % block ≠ 0)
  let onSide ← coins f.sides
  let (onBlock, _) ← eqCoins (max 1 (blocks - used + (ragged.map (·.chunks)).sum)) 16; let (onA, _) ← eqCoins block 16
  -- The words of block b from its place a on.
  let from' (a : ℕ) (u : List Ix → Ex) (k b : Ix) := sum side < f.sides, h < block - a, card < c - a / run, i < run;
    same (↑(a % run) + h) (run * card + i) * onSide side * onBlock [k] * onA [a + h] * u [↑(a / run) + card, side, b, i]
  claim f.u fun u => sum b < blocks - used; from' 0 u b (used + b)
  for (t, (first : ℕ)) in ragged.zip (starts (ragged.map (·.chunks)) (blocks - used)) do
    claim f.u fun u => sum j1 < t.J1, j2 < t.J2; from' (t.A % block) u (first + t.J2 * j1 + j2) (t.blockAt j1 j2 ↑(t.blocks - 1))

/-- u lies at the start of its sheet, whose reduction r left a point on (card, row, column). -/
def Folded.pointOf (f : Folded) (r : Reduced) : P PointOfU := do
  let [c, _, blocks, run] := f.u.shape | throw "u"
  require (run ∣ r.weights[2]!.size) "rows of whole runs"
  let (low, high) := r.points[2]!.splitAt (log2 run); let n := r.weights[2]!.size / run
  let low ← eqArray low run; let high ← eqArray high n
  pure ⟨← define "high point" <| arr side < f.sides, b < blocks;
          sum row < r.weights[1]!.size, i < n; same (n * row + i) (blocks * side + b) * r.eq 1 row * high [i],
        ← define "low point" (arr j < block; sum card < c, i < run; same j (run * card + i) * r.coef 1 * r.eq 0 card * low [i])⟩
end Readable
