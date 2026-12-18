-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tests of whole numbers under random 0/1 weights (spec/PROTOCOL.md, section 6). -/
import Protocol.Sheet
import Protocol.Matrix
import Protocol.Table
namespace Readable
open List

def largest (l : List ℕ) : ℕ := l.foldl max 0
/-- n random bits of the last toss, 256 a string. -/
def randomBits (rank n : ℕ) (risk : ℚ≥0 := 0) : P Leaf := do
  made "pool" (← strings (ceilDiv n 256) (.strings rank) risk) (.bits [n - 1])
/-- Room for sums that honest entries keep within ± most. Their bits follow under root E. -/
def Sheet.addSums (sheet : Sheet) (shape : List ℕ) (most : ℕ) : O Secret := do
  let Z ← sheet.add shape; hint "sums" Z; bound sheet Z (most.size + 1); pure Z

/-! ## Tensors: the ring -/
/-- A tensor on each card, cut into (run, row, column), whose honest entries have so many bits. The last run may be short.
The test keeps its entries within reach bits. -/
structure Whole where
  (runs rows columns bits : ℕ)
  reach : ℕ := 92
/-- Tensors of one reach share sums. Their runs are dealt to so many parts that the sums are short enough.
A reach of 92 bits has one part. Only classes have other reaches. -/
def ringSums (ys : List Whole) (reach : ℕ) : P (ℕ × ℕ) := do
  let most (parts : ℕ) := ((ys.filter (·.reach = reach)).map fun y => ceilDiv y.runs parts * y.rows * y.columns * 2 ^ y.bits).sum
  let some parts := (range' 1 64).find? fun n => (most n * 128 * 248).size + 3 ≤ reach | throw "out of reach"
  pure (parts, most parts * 128 * 248)
/-- Adds minus the sums at x, and evaluates the polynomials (bits, how many, their length) there. -/
def ringAt (x : Leaf) (onCard : Coin) (Zs : List (Secret × Arr)) (b : List (Leaf × ℕ × ℕ)) : P (List Leaf) := do
  let c ← cards; let powers ← define "powers" (arr h < 864; x.power h [0])
  for (Z, onPart) in Zs do
    claim Z fun Z => -sum card < c, part < onPart.size, l < 27, k < 32;
      onCard card * onPart [part] * powers [32 * l + k] * Z [card, 27 * part + l, k]
  b.mapM fun (b, n, length) => do
    feed (← define "polynomials at x" (arr i < n; sum k < length; b [length * i + k] * x.power k [0]))
/-- Draws 0/1 polynomials b1, b2, b3 on columns, rows and runs. **Root B** takes each card's Z = the sum of b1 b2 b3 y, 27 x 32
words a part. (The script says when, behind root A and private outputs.) Batches in that this holds at x, the first of two coins.
The caller owes, for each tensor y, the term onCard x onRun x onRow x onColumn x y. -/
def ringUnder (top : ℕ) (ys : List Whole) : O (Coin × List (Ix → Ex) × Leaf × Leaf) := do
  let p ← parameters; let lengths := [128, 248, 488]
  let reaches := (top :: ys.map (·.reach)).eraseDups; let sums ← reaches.mapM (ringSums ys ·)
  require (sums.head!.1 = 1) "out of reach"
  let runs := ys.map fun y => roundUp y.runs sums[reaches.idxOf y.reach]!.1
  let sizes := [largest (ys.map (·.columns)), largest (ys.map (·.rows)), runs.sum]
  work p.bitsWork
  let b ← (sizes.zipWith (· * ·) lengths).mapM (randomBits 0 · (1 / 2 ^ 121))
  let rootB ← newSheet "subset sums"
  let Zs ← (reaches.zip sums).mapM fun (reach, parts, most) => do
    hint "ring sums" (ys, b, reach); rootB.addSums [27 * parts, 32] most
  rootB.commit
  work (p.work + 4)
  let x ← made "point" (← coins 2 (apart := true) (degreeRisk 863)) .points
  newWork p.work
  let onCard ← coins p.cards; let onParts := (arr _i < 1; 1) :: (← sums.tail.mapM (coinArray [·.1]))
  let [onColumn, onRow, onRun] ← ringAt x onCard (Zs.zip onParts) (b.zip (sizes.zip lengths)) | throw "ring"
  let onRuns := ys.zipWith (ys := starts runs) fun y (first : ℕ) i =>
    let onPart := onParts[reaches.idxOf y.reach]!; let share := ceilDiv y.runs onPart.size
    sum part < onPart.size, run < share; same i (share * part + run) * onPart [part] * onRun [first + share * part + run]
  pure (onCard, onRuns, onRow, onColumn)
/-- From 88 bits on, all have the least reach among them. -/
def ringTest (ys : List Whole) : O (Coin × List (Ix → Ex) × Leaf × Leaf) :=
  let top := ((ys.map (·.reach)).filter (88 ≤ ·)).foldl min 92
  ringUnder top (ys.map fun y => { y with reach := min y.reach top })

/-! ## Planes: the chain
16 groups have four levels of 8, 10, 12 and 12 sums. B1 runs over (place in a period, lane), B2 over periods, B3 over rows
and B4 over (card, chunk). -/
def Chain.period : ℕ := 2048
def bitsAxes (n : ℕ) : List ℕ := replicate n 2
def binary (is : List Ix) : Ix := digits (is.map (·, 2))
/-- **Windows.** The weight of entry j in sum k is a bit of the run of random bits whose ternary digits are k_b + j_b. -/
def window (ks js : List Ix) : Ix := digits ((ks.zipWith (· + ·) js).map (·, 3))
structure Chain where
  (B1 B2 B3 B4 : Leaf)
  (periods rows chunks : ℕ)
deriving Inhabited
/-- Straight after root A. B1 carries the risk of all four. -/
def drawChain (tables : List Placed) : P Chain := do
  let p ← parameters
  let periods := ceilDiv (largest (tables.map (·.A))) Chain.period; let rows := roundUp (largest (tables.map (·.rows))) 64
  let chunks := roundUp (tables.map (·.chunks)).sum (64 / p.cards)
  let windows (n : ℕ) := randomBits 1 (3 ^ 7 * roundUp (n / 64) 8)
  work p.bitsWork
  pure ⟨← randomBits 1 (3 ^ 7 * Chain.period / 4) (1 / 2 ^ 120), ← randomBits 1 (16 * 10 * 8 * periods),
    ← windows (10 * rows), ← windows (chunks * p.cards), periods, rows, chunks⟩
/-- Root C takes the 16 x 12 x 12 sums Z. -/
def Sheet.addChain (sheet : Sheet) (tables : List Placed) : O Secret := do
  let c ← cards; sheet.addSums [16 * 12 / c, 12] (8 * 10 * 32 * c * (tables.map fun t => t.places * t.rows).sum)
/-- B3 or B4 under weights on entries (h, six bits j) and on sums (group, k < 12). A window has j, the group and k mod 4. -/
def weighBits (B : Leaf) (onH : Arr) (onJ : List Ix → Ex) (onSum : Ix → Ix → Ex) : W Leaf := do
  let runs ← define "weighed runs" <| arr t < 3 ^ 7;
    .overAll onH.shape fun h => onH h * B [B.shape.prod / 3 ^ 7 * t + digits (h.zip onH.shape)]
  let shape := bitsAxes 4 ++ [3, 2, 2]
  let sums ← define "weighed windows" ⟨shape, fun k => .overAll (bitsAxes 6) fun j =>
    onJ j * runs [3 ^ 6 * k[4]! + window (k.eraseIdx 4) j]⟩
  feed (← define "weighed bits" (arr ; .overAll shape fun k => onSum (binary (k.take 4)) (binary (k.drop 4)) * sums k))
/-- Batches in that Z is right. Two sum-checks undo levels 4 and 3, with B4 and B3 as masked operands. Left is a claim on each
table's row values under v(a, lane) = the sum of onSums x B2 B1, which stays masked. Returns these values and onSums. -/
def Chain.test (x : Chain) (Z : Secret) (tables : List Placed) : O (List Secret × (Ix → Ix → Ex)) := do
  let c ← cards; let near := 64 / c
  let g4 ← coins (16 * 12) (apart := true); let g3 ← coins 12 (apart := true)
  claim Z fun Z => -sum card < c, l < 16 * 12 / c, k < 12; g4 (16 * 12 / c * card + l) * g3 k * Z [card, l, k]
  let both := replicate 2 ([0, 1, 2], 1)
  -- On (card, chunk, group): the sums of level 3 under g3, times B4 under g4.
  hint "upper chain" (x, g4, g3)
  let [upper] := (← move [{ dims := stacked [c, x.chunks, 16], byCard := true, unknown := both }]).left | throw "chain"
  let (low, high) := upper.points[1]!.splitAt (log2 near); let low ← eqArray low near
  let value ← weighBits x.B4 (← eqArray high (x.chunks / near))
    (fun j => low [binary (j.take (log2 near))] * upper.eq 0 (binary (j.drop (log2 near))))
    fun g k => upper.eq 2 g * g4 (12 * g + k)
  addKnown (upper.coef 1 * value [])
  -- On (group, sum, row): the sums of level 2 at that point, times B3 under g3.
  hint "lower chain" (x, upper, g3)
  let [lower] := (← move [{ dims := stacked [16, 10, x.rows], unknown := both }]).left | throw "chain"
  let (low, high) := lower.points[2]!.splitAt 6; let low ← eqArray low 64; let high ← eqArray high (x.rows / 64)
  let value ← weighBits x.B3 (arr k < 10, h < x.rows / 64; lower.eq 1 k * high [h]) (low [binary ·])
    fun g k => lower.eq 0 g * upper.eq 2 g * g3 k
  addKnown (lower.coef 1 * value [])
  let values ← (tables.zip (starts (tables.map (·.chunks)))).mapM fun (t, (first : ℕ)) => do
    let z ← newSecret [c, t.J1, t.J2, t.rows]
    claim z fun z => sum card < c, j1 < t.J1, j2 < t.J2, row < t.rows;
      lower.coef * upper.coef * upper.eq 0 card * upper.eq 1 (first + t.J2 * j1 + j2) * lower.eq 2 row * z [card, j1, j2, row]
    pure z
  pure (values, fun g k => lower.eq 0 g * lower.eq 1 k)
/-- The sums of v over each block, under onLane and the weights onCard x eq(r, i) on the block's places (card, i).
A window of B1 has the lane and the place mod 4, the group and the sum's number. -/
def Chain.byBlock (x : Chain) (onSums : Ix → Ix → Ex) (onLane onCard : Arr) (r : List Coin) : W Leaf := do
  let n := block / onCard.size / 4; let pieces := Chain.period / block
  let low ← eqArray (r.take 2) 4; let high ← eqArray (r.drop 2) n
  let onH ← define "on runs of bits" <| arr h < block / 4;
    sum card < onCard.size, i < n; same h (n * card + i) * onCard [card] * high [i]
  let runs ← define "weighed runs" <| arr t < 3 ^ 7, piece < pieces;
    sum h < block / 4; onH [h] * x.B1 [Chain.period / 4 * t + block / 4 * piece + h]
  let sums ← define "weighed windows" ⟨pieces :: bitsAxes 7, fun k => .overAll (bitsAxes 7) fun j =>
    low [binary (j.take 2)] * onLane [binary (j.drop 2)] * runs [window k.tail j, k.head!]⟩
  feed <| ← define "v by block" <| arr b < x.periods * pieces;
    sum i < x.periods, piece < pieces, k2 < 10; .overAll (bitsAxes 7) fun k => same b (pieces * i + piece) *
      onSums (binary (k.take 4)) k2 * sums (piece :: k) *
      x.B2 [digits [(i, x.periods), (binary (k.take 4), 16), (k2, 10), (binary (k.drop 4), 8)]]
end Readable
