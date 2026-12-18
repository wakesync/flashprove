-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sheets, masks, words and the move (spec/PROTOCOL.md, sections 3 and 4). -/
import Protocol.OpenOracles
namespace Readable
open KL List

def Sheet.state (s : Sheet) : O SheetState := do
  require (s.number < (← get).sheets.size) "no such sheet"; return (← get).sheets[s.number]!
def Sheet.change (s : Sheet) (f : SheetState → SheetState) : O Unit :=
  modify fun x => { x with sheets := x.sheets.modify s.number f }
/-- The rows' length is a multiple of grain. -/
def newSheet (name : String) (grain := 1) (maskedWeights := 0) : O Sheet := do
  let all ← newPending [← cards, 0]
  modifyGet fun x => (⟨x.sheets.size⟩, { x with sheets := x.sheets.push { name, all, grain, maskedWeights } })
/-- A power of two, of which n entries hold at most so many. -/
def unit (n most : ℕ) : ℕ := 2 ^ log2 (ceilDiv n most)
/-- Room for an array on each card (the first index). It is aligned, so that its weights meet a point digit by digit. -/
def Sheet.add (s : Sheet) (shape : List ℕ) : O Secret := do
  let x ← s.state; let n := shape.prod
  let first := roundUp x.size ((unit n 512).lcm (n.gcd x.grain))
  require (x.oracle.rows = 0 ∧ x.size ≤ first) "the sheet is committed"
  s.change ({ · with size := first + n }); pure { x.all.part first shape with stop := first + n }
/-- Room for an array of n entries that the cards share. -/
def Sheet.share (s : Sheet) (n : ℕ) : O (Secret × Secret) := do
  require ((← cards) ∣ n) "shares"
  let area ← s.add [n / (← cards)]; let x ← newPending [n]
  s.change fun y => { y with dealt := y.dealt ++ [(area, x)] }; pure (area, x)
def Sheet.addShared (s : Sheet) (n : ℕ) (masks := false) : O Secret := do
  require (n < 2 ^ 40) "shares"
  let (area, x) ← s.share n; hint "shared" (area, x, masks); pure x
/-- A held sheet isn't opened, since terms are still to come. -/
def Sheet.hold (s : Sheet) : O Unit := s.change fun x => { x with held := x.held + 1 }
def Sheet.release (s : Sheet) : O Unit := s.change fun x => { x with held := x.held - 1 }
/-- The sheet is committed. Terms on rows of earlier oracles move to the rows' values that it holds. -/
def Sheet.settle (s : Sheet) : O Unit := do
  let y ← s.state; let c ← cards
  for x in y.all :: y.dealt.map (·.2) do fix x
  let (now, promised) := (← get).promised.partition (·.values.key = y.all.key)
  for x in now do for (rows, weight) in x.onRows do
    claim x.values fun v => sum card < c, row < rows; weight row * x.onCard card * v [card, row]
  let stack ← (← get).stack.toList.mapM fun z => do
    let (now, promised) := z.promised.partition (·.2.1.key = y.all.key)
    for (k, values, w) in now do claim values fun v => sum card < c, row < k.rows; w [k.rows * card + row] * v [card, row]
    pure { z with promised, valued := z.valued ++ now.map fun (k, values, _) => (k, values) }
  modify fun z => { z with promised, valued := z.valued ++ now, stack := stack.toArray }
def Sheet.commit (s : Sheet) : O Unit := do
  let x ← s.state; let grain := x.grain.lcm (unit x.size 1024)
  let (code, rows) ← chooseCode [(ceilDiv x.size grain, grain)]
  let columns := code.length / (← cards)
  require (x.oracle.rows = 0 ∧ x.size ≤ rows * columns) "the sheet is committed"
  hint "sheet" (x.all, code)
  let oracle ← commitOracle x.name code rows
  s.change ({ · with oracle, columns, size := rows * columns }); s.settle
  modify fun y => { y with openSheets := y.openSheets ++ [s] }
/-- Takes the terms on a sheet's entries off the claim, and ends its masks. The caller owes these weights on (card, i). -/
def Sheet.weights (s : Sheet) : O Arr := do
  let x ← s.state; let c ← cards
  require ((← get).lasting.all (·.sheet ≠ s.number)) "masks last"; fixed x.all
  for (area, shared) in x.dealt do
    let w ← define "weights on" (← weightsOn shared); let n := area.shape[1]!
    claim area fun a => sum card < c, j < n; w [n * card + j] * a [card, j]
  s.change ({ · with dealt := [] })
  modify fun z => { z with pool := z.pool.filter (·.sheet.number ≠ s.number)
                           spare := z.spare.filter (·.sheet.number ≠ s.number) }
  defineApart "weights on" (← weightsOn x.all [c, x.size])

/-! ## Masks -/
/-- Later masks come from this sheet, which stays open as long as they do. -/
def Sheet.addPool (s : Sheet) (size : ℕ) : O Unit := do
  let masks ← s.addShared (roundUp size (← cards)) true; modify ({ · with pool := some { sheet := s, masks } })
/-- Masks for what the pool can't hold. -/
def Sheet.addSpare (s : Sheet) (size : ℕ) : O Unit := do
  let masks ← s.addShared (roundUp size (← cards)) true; modify ({ · with spare := some { sheet := s, masks } })
/-- Committed random words that nobody has used. If there are too few, a sheet of masks is committed. -/
def masks (shape : List ℕ) : O Secret := do
  let n := shape.prod; let fits (x : Option Pool) := x.filter fun y => y.used + n ≤ y.masks.shape.prod
  require (0 ∉ shape) "no masks"
  if let (none, some x) := (fits (← get).pool, fits (← get).spare) then
    fixed x.masks; modify ({ · with spare := some { x with used := x.used + n } }); return x.masks.part x.used shape
  if (fits (← get).pool).isNone then let s ← newSheet "masks"; s.addPool (n + (← parameters).pool); s.commit
  let some x := fits (← get).pool | throw "no masks"
  fixed x.masks; modify ({ · with pool := some { x with used := x.used + n } }); pure (x.masks.part x.used shape)

/-- **The move**: one sum-check for these summands, in as many rounds as the longest needs.
It is bare if the index, constants and coins decide all operands. For proofs: alive is how many coefficients must not be 0. -/
def moveAlive (alive : ℕ) (summands : List Summand) (bits : Option ℕ := none) (bare := false) (least := 1) : O Outcome := do
  require (summands.all fun s => !s.unknown.isEmpty && s.operands.all (·.1.all (· < s.dims.length))) "axes"
  let rounds := (summands.map (·.rounds)).foldl max least
  let summands := summands.map (·.placed rounds); let picked ← advisedOperands
  let (summands, advised) := (summands.mapIdx fun n s => s.veiled (64 * n + · + 1 ∈ picked)).unzip
  let g := degrees rounds summands bare
  require (summands.all fun s => s.fits g !bare && (s.lanes.isNone || 8 ≤ g.at' 4)) "a summand doesn't fit"
  let m ← if bare then pure none else some <$> masks [g.masks + padsOf summands]
  hint "products" (g, summands, advised)
  let x ← sumcheck g summands m (bits.getD (← parameters).work) (risk := degreeRisk alive)
  let (left, terms) := (x.left.zipWith (·.unveiled) advised).unzip
  addKnown (total terms)
  if 0 ∈ picked then absorbKnown
  pure { x with left }
def move (summands : List Summand) (bits : Option ℕ := none) (bare := false) (least := 1) : O Outcome :=
  moveAlive 0 summands bits bare least
/-- What the unknown operands of a bare summand follow from: numbers, and vectors with their lengths. -/
abbrev Source := List ℕ × List (ℕ × (Ix → Ex))
def coinVector (r : List Coin) : ℕ × (Ix → Ex) := (r.length, fun i => total (r.mapIdx fun j k => same i j * k))
/-- A bare move. A class notes all that the prover reads, as none of it may rest on words. -/
def moveOpenly (summands : List Summand) (sources : P (List Source)) : O Outcome := do
  let x ← move summands (bare := true)
  if ← inClass then
    require (x.values.shape = [padsOf summands]) "advised operands"
    let all := summands.zip (← sources); let vector (y : ℕ × (Ix → Ex)) := arr i < y.1; y.2 i
    let read := all.map fun (s, _, more) =>
      s.known.map (fun (axes, y) => Arr.mk (axes.map (s.dims[·]!.size)) y) ++ more.map vector
    vouch (all.map fun (s, numbers, _) => numbers :: s.dims.map (·.size) :: s.known.map (·.1))
      (← ([vector (coinVector x.point)] :: read).mapM (·.mapM (define "read" ·))) (x.messages ++ [x.values])
  pure x

/-! ## Words -/
/-- Commits arrays (places, words of a place) that are too large for dense weights. -/
def commitWords (name : String) (arrays : List (ℕ × ℕ)) : O (List Words) := do
  let (code, rows) ← chooseCode arrays
  let firsts := arrays.scanl (fun first (places, width) => first + ceilDiv places rows * width) 0
  hint "rows of words" (arrays.zip firsts, code, rows)
  let oracle ← commitOracle name code rows
  let all ← (arrays.zip firsts).mapM fun ((places, width), first) => do
    let key := 2 * (← fresh)
    modifyGet fun x => (Words.mk x.words.size places width rows (ceilDiv places rows) first key,
      { x with words := x.words.push (#[], false) })
  modify fun x => { x with openWords := x.openWords ++ [(oracle, all)] }; hint "words" (oracle, all); pure all
/-- Adds onPlace x onCard x onWord x the words. onPlace is on (place) or on (card, place). -/
def Words.claim (w : Words) (onPlace : Arr) (onCard : Option Arr) (onWord : Arr) : O Unit := do
  require (!(← get).words[w.number]!.2 ∧ onPlace.shape.getLast! ≤ w.rows * w.run ∧ onWord.size = w.width) "words"
  require ((← get).openWords.any (w ∈ ·.2) ∧ onPlace.shape.length ∈ [1, 2]) "words"
  let term : WordTerm := ⟨← define "weights on places" (onPlace.padded (w.rows * w.run)), ← define "weights on words" onWord,
    ← onCard.mapM (define "weights on cards" ·)⟩
  modify fun x => { x with words := x.words.modify w.number fun y => (y.1.push term, y.2) }
/-- It has all its terms. -/
def Words.close (w : Words) : O Unit := modify fun x => { x with words := x.words.modify w.number (·.1, true) }

/-! ## Whole numbers (section 6) -/
/-- The bits of these committed numbers go into the next sheet of folds. -/
def bound (sheet : Sheet) (numbers : Secret) (width : ℕ) : O Unit := do
  underPrime width
  require (sheet.number < (← get).sheets.size ∧ numbers.shape.head? = some (← cards)) "numbers"
  sheet.hold; modify fun x => { x with bounded := x.bounded ++ [{ sheet, numbers, width }] }
/-- Numbers on two axes wait. -/
def layBits (sheet : Sheet) : O Unit := do
  let bounded ← (← get).bounded.mapM fun z => if z.numbers.shape.length = 2 then pure z else
    return { z with bits := ← z.bits.getDM do
      let x ← sheet.add (z.numbers.shape.tail ++ [z.width]); hint "bits" (z.numbers, z.width, x); pure x }
  modify ({ · with bounded })
/-- Batches in that the bits are bits, and spell the numbers plus half their range. -/
def testBits : O Unit := do
  for z in (← get).bounded do for bits in z.bits do
    let [c, left, k] := z.numbers.shape | throw "numbers"
    fixed bits; fixed z.numbers
    let g ← coins (left * c); let g' ← coins k; let onBit ← coins z.width
    let powers ← constants ((range z.width).map (2 ^ ·))
    let each (f : List Ix → Ex) := sum card < c, l < left, d < k; g (left * card + l) * g' d * f [card, l, d]
    claim z.numbers each; addKnown (each fun _ => .number (2 ^ (z.width - 1)))
    claim bits fun x => -each fun i => sum b < z.width; (powers [b] + onBit b) * x (i ++ [b])
    claim bits (fun x => each fun i => sum b < z.width; onBit b * x (i ++ [b])) 2
    z.sheet.release
  modify fun x => { x with bounded := x.bounded.filter (·.bits.isNone) }
end Readable
