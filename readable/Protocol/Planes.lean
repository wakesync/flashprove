-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the index holds (spec/PROTOCOL.md, sections 10 and 12), as definitions on fixed random strings and the circuit's file.
Place x of a side is (block, card, low), and its column on the card is (block, low). -/
import Protocol.ForProofs.Layouts
import Protocol.Stack
namespace Readable
open KL List

/-- n bits in so many digits of nearly equal length, the lowest first. -/
def digitBits (n count : ℕ) : List ℕ := (range count).map fun i => n / count + if i < n % count then 1 else 0
/-- One of the two steps of a dealing. Each source adds so many values to the entries of one cell. Cells lie in equal parts. -/
structure Gather where
  (values cells parts : ℕ)
deriving Inhabited
namespace Gather
variable (g : Gather)
def bits : List ℕ := digitBits (log2 g.cells) (min 4 (ceilDiv (log2 g.cells) 3))
def room : ℕ := 2 ^ log2 g.cells
/-- The planes come in runs: the values, a one-hot for each digit of the cell's number in its part, and one for the part. -/
def runs : List ℕ := g.values :: g.bits.map (2 ^ ·) ++ [g.parts]
def planes : ℕ := g.runs.sum
/-- The entry of a source in this row of the planes, from its values and its one-hot on (cell, part). -/
def plane (first : ℕ) (row : Ix) (value : Ix → Ex) (target : Ix → Ix → Ex) : Ex :=
  (sum v < g.values; same row (first + v) * value v) + total ((starts g.runs first).tail.mapIdx fun i (start : ℕ) =>
    .overAll g.runs.tail fun vs => same row (start + vs[i]!) * target (digits (vs.zip g.runs.tail).dropLast.reverse) vs.getLast!)
end Gather
/-- For each dealing the steps from places to first sums (cube c lies on card c mod cards), and from these to syndromes. -/
def Matrix.gathers (A : Matrix) (cards : ℕ) : List (Gather × Gather) :=
  A.dealings.zipWith (fun (k, _) n => (⟨k + 1, A.places / 2 ^ k / cards, cards⟩, ⟨16, n / 32, 2⟩)) A.sums
/-- The first row of each dealing's planes by place. Row 0 is empty. Dealing 0 takes the places in order and has only signs. -/
def Matrix.rows (A : Matrix) (cards : ℕ) : List ℕ := 1 :: ((A.gathers cards).tail.map (·.1.planes)).scanl (· + ·) 2

/-- Attempts at drawing a matrix (spec/MATRIX.md). -/
def tries := 8
/-- The names of all listed matrices, each with the number of its strings. -/
def matrixStrings : List (List UInt8 × ℕ) := matrices.map fun A =>
  ((A.places :: A.range :: A.dealings.flatMap fun q => [q.1, q.2]).flatMap (FlashProve.Compiler.littleEndian 4),
    2 * tries * (A.dealings.map (Run.strings A.places)).sum)
/-- An array that the strings of a matrix make (KL.Run.Kinds.gen). -/
def Matrix.drawn (A : Matrix) (name : String) (kind : ℕ) (shape : List ℕ) (bound : ℕ) : P Leaf := do
  require (!(← get).salted ∧ (← get).delegates) "no fixed string"
  let x ← computed name shape
  modify fun s => { s with drawn := s.drawn.push (x.id, matrices.idxOf A, .matrix kind (tops shape) bound) }; pure x
def Matrix.kind (A : Matrix) : Run.MatKind :=
  { A with offsets := false, slots := A.places, width := 1, tries, sides := 2, places := [A.places] }

/-- A dealing as a product (KL.Run.MatKind.plane): a place has a sign and a slot (cube, address); first sum q of a cube adds the
addresses in its half q; a first sum has 16 letters, with which it enters its block (half, number) of syndromes. -/
structure Dealt where
  (k : ℕ) (cube mix : Gather) (sign slot letter block half : Leaf)
deriving Inhabited
/-- For each side four tensors on (card, row, column): the planes by place, and for each dealing those by first sum. -/
def Matrix.planes (A : Matrix) (kind : ℕ) : P (List Leaf) := do
  let cards ← cards; let run := block / cards
  discard <| A.drawn "K" kind [2 * A.places, A.syndromes] A.bound
  let dealt ← (A.dealings.zip (A.gathers cards)).zipIdx.mapM fun (((k, _), cube, mix), j) => do
    -- The numbers of the parts are KL.Run.Kinds.gen's.
    let drawn (name : String) (which rows columns : ℕ) :=
      A.drawn name (kind + 2 ^ 24 * (which + 8 * j)) [rows, columns] (2 ^ 127 * rows)
    let sign ← drawn "sign" 1 (2 * A.places) 1
    let slot ← drawn "slot" 2 (2 * A.places) (cube.room * cards * 2 ^ k)
    let letter ← drawn "letter" 3 (2 * A.firstSums k) 16
    let target ← drawn "block" (4 + 32 * mix.room) (2 * A.firstSums k) (2 * mix.room)
    let block ← define "block" <| arr i < 2 * A.firstSums k, h < 2, b < mix.room;
      sum y < mix.cells; same b y * target [i, mix.room * h + y]
    pure ({ k, cube, mix, sign, slot, letter, block, half := ← drawn "half" 5 (2 ^ k) (k + 1) } : Dealt)
  [0, 1].flatMapM fun side => do
    let byPlace ← define "planes" <| arr card < cards, row < (A.rows cards).getLast!, column < A.places / cards;
      sum high < A.places / block, low < run; same column (run * high + low) *
        let x : Ix := ↑(side * A.places) + block * high + run * card + low
        same row 1 * dealt[0]!.sign [x, 0] + total ((dealt.zip (A.rows cards)).tail.map fun (d, first) =>
          let slot (c owner a : Ix) := d.slot [x, 2 ^ d.k * (cards * c + owner) + a]
          d.cube.plane first row
            (fun q => sum c < d.cube.room, owner < cards, a < 2 ^ d.k; d.sign [x, 0] * slot c owner a * d.half [a, q])
            fun c owner => sum a < 2 ^ d.k; slot c owner a)
    let bySum ← dealt.mapM fun d => define "planes" <| arr card < cards, row < d.mix.planes, column < 16 * d.cube.cells;
      sum c < d.cube.cells, q < d.k + 1; same column (16 * c + q) *
        let f : Ix := ↑(side * A.firstSums d.k) + (d.k + 1) * (cards * c + card) + q
        d.mix.plane 0 row (d.letter [f, ·]) fun b h => d.block [f, h, b]
    pure (byPlace :: bySum)

/-- The weight on a row of the planes, after a sum-check has given each factor its coefficient. -/
def onPlanes (first : ℕ) (weights : List Arr) (coefs : List Ex) (row : Ix) : Ex :=
  total ((weights.zip (coefs.zip (starts (weights.map (·.size)) first))).map fun (w, coef, (start : ℕ)) =>
    sum v < w.size; same row (start + v) * coef * w [v])
/-- The one-hot digits of the gates' addresses on (card, digit and its value, side and gate), read from the circuit's file. -/
def addressDigits (file gates : ℕ) (bits : List ℕ) : P Leaf := do
  let c ← cards
  let oneHots ← (bits.zip (starts bits)).mapM fun (n, low) => given "digit" [c * 2 * gates, 2 ^ n] (.digit file low n)
  define "rows" <| arr card < c, row < (bits.map (2 ^ ·)).sum, i < 2 * gates;
    onPlanes 0 (oneHots.map fun d => arr v < d.shape[1]!; d [2 * gates * card + i, v]) (bits.map fun _ => 1) row

/-- A kept oracle of the index. -/
inductive Indexed | planes (used : List Matrix) | addresses (file gates : ℕ) (bits : List ℕ)
deriving DecidableEq
def bySize (used : List Matrix) : List Matrix :=
  let key (A : Matrix) := A.places :: A.dealings.flatMap fun q => [q.1, q.2]; used.eraseDups.sortBy (key · ≤ key ·)
/-- Matrices are listed under the numbers from 2 ^ 21 on. -/
def Indexed.kinds : Indexed → Run.Kinds
  | planes used => used.mapIdx fun i A => (2 ^ 21 + i, A.kind)
  | addresses .. => []
/-- Its tensors on (card, row, column). -/
def Indexed.tensors : Indexed → P (List Leaf)
  | planes used => (used.zipIdx (2 ^ 21)).flatMapM fun (A, kind) => A.planes kind
  | addresses file gates bits => return [← addressDigits file gates bits]
def Indexed.layout (x : Indexed) (first cards length width : ℕ) : Kept := match x with
  | planes used => layTensors 2 first cards (length / cards) width (grows := true) <|
      used.flatMap fun A => flatten <| replicate 2 <|
      ((A.rows cards).getLast!, A.places / cards, 1) :: (A.gathers cards).map fun (cube, mix) => (mix.planes, 16 * cube.cells, 1)
  | addresses _ gates bits => layTensors 2 first cards (length / cards) width [((bits.map (2 ^ ·)).sum, 2 * gates, 1)]
/-- **The rows of the index** on (column, row), from the tensors of its kept oracles. -/
def layIndex (length width : ℕ) (all : List (ℕ × Indexed)) : P Arr := do
  let cards ← cards; let run := length / cards
  let all ← all.mapM fun (first, x) => return (x.layout first cards length width, ← x.tensors)
  require (all.map (·.1.first) = starts (all.map (cards * ·.1.rows))) "the index has gaps"
  let laid ← all.mapM fun (c, tensors) => do
    require (laidApart (cards * c.rows) run c.parts c.tensors (tensors.map (·.shape))) "tensors overlap"
    let parts ← c.parts.zipIdx.mapM fun ((rows, columns), number) => define "part" <| arr card < cards, i < rows * columns;
      total (((c.tensors.zip tensors).filter (·.1.part = number)).map fun (t, x) =>
        sum r < t.rows, j < x.shape.getLast!; same i (t.first + t.pitch * r + j) * x [card, r, j])
    define "rows of" <| arr card < cards, row < cards * c.rows, column < run;
      total ((parts.zip (c.parts.zip (starts (c.parts.map (·.1))))).map fun (part, (rows, columns), (first : ℕ)) =>
        sum r < rows, j < columns; same row (first + r) * same column j * part [card, columns * r + j])
  pure <| arr column < length, row < cards * (all.map (·.1.rows)).sum; total ((all.zip laid).map fun ((c, _), x) =>
    sum card < cards, j < run, k < cards, r < c.rows;
      same column (run * card + j) * same row (c.first + cards * r + k) * x [card, c.rows * k + r, j])
/-- The steps so far and these rows define the index. They read only public arrays, and are no part of a proof's check.
Returns the code word of n positions, and its answers. -/
def sealIndex (n : ℕ) (kinds : Run.Kinds) (a : Arr) : P (Codeword × Leaf) := do
  let s ← get; let steps := s.steps.push (.define indexRows a.body.1 ((unmasked s.classed a.body.2).map overPrime))
  let [length, rows] := a.shape | throw "rows"
  require (s.tosses.isEmpty ∧ s.indexSteps.isEmpty ∧ s.checks.isEmpty ∧ s.delegated.isNone ∧ s.known.isEmpty ∧
    (s.terms.isEmpty ∧ s.advised.isEmpty) ∧
    (0 < n ∧ 0 < length ∧ 0 < rows ∧ n = 2 ^ 31 ∧ length = 2 ^ 27 ∧ rows ≤ 4096 ∧ (s.salted → kinds.isEmpty)) ∧
    (s.fed.isEmpty ∧ s.data.size ≤ 16 ∧ s.data.all (·.2.2 matches .digit ..)) ∧
    steps.all fun | .define _ _ body => (ids body).all (2 ^ 25 ≤ ·) | _ => false) "index"
  set { s with steps := #[], defined := {}, indexSteps := steps, kinds, positions := n }
  pure (⟨indexWord, n, rows, true⟩, ⟨indexAns, [2, rows]⟩)
/-- It comes first. -/
def defineIndex (n length width : ℕ) (all : List (ℕ × Indexed)) : P (Codeword × Leaf) := do
  let s ← modifyGet fun s => (s, { s with steps := #[], defined := {} })
  require (s.names.isEmpty ∧ s.steps.isEmpty ∧ s.indexSteps.isEmpty ∧ s.data.isEmpty) "the index comes first"
  let x ← layIndex length width all >>= sealIndex n (all.flatMap (·.2.kinds))
  modifyGet fun t => (x, { t with steps := s.steps, defined := s.defined })
end Readable
