-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Stacks and their running folds (spec/PROTOCOL.md, section 4), and the tie of a copy to the first table (section 13). -/
import Protocol.Hiding.OverTiles
namespace Readable
open KL List

/-- Where the pad of a commitment's rows begins. -/
def padStartOf (randomness : ℕ) : ℕ := randomness - randomness / 256
/-- A stack's word, answers and points have fixed numbers. The author picks the number of positions. -/
def newStack (word : Codeword) (answers points : Leaf) (randomness length width : ℕ) : P Stack := do
  let [t] ← choice "positions" | throw "positions"
  let c ← cards; let n := word.n
  require (t ≤ 1024 ∧ n ∣ 2 ^ 34 ∧ c ∣ randomness ∧ c * width ∣ length ∧ width = 2 ^ log2 width) "stack"
  let code : Code := { n, t, randomness, padStart := padStartOf randomness, length }
  require code.fits "code"
  pure { oracle := ⟨code, word.rows, word, answers, points⟩, width }
def givenStack (word n randomness length rows : ℕ) :=
  newStack ⟨word, n, rows, word = indexWord⟩ ⟨word + 1, [2, rows]⟩ ⟨word + 2, [2]⟩ randomness length

/-- Lays tensors (rows, columns, bytes of an entry) into runs. Rows are padded to the length least and to whole places.
A large tensor is a part of its own, whose rows have whole places and steps, or which ends in zeros if it grows.
The small ones share a part for each size of entries. A reader may skip this; see fits. -/
def layTensors (stack first cards run width : ℕ) (tensors : List (ℕ × ℕ × ℕ)) (least := 0) (grows := false) (step := 1) : Kept :=
  let pitch (columns : ℕ) := roundUp (max columns least) width
  let (large, small) := tensors.zipIdx.partition fun ((r, c, _), _) => min (4 * run) (2 ^ 29) ≤ r * c ∧ pitch c = c
  let own := large.map fun ((r, c, _), _) =>
    let unit := width.lcm (if r * c % step = 0 then step else 1); let least := ceilDiv (r * c) run
    let rows := ((range' least 4096).find? fun k => r * c % (k * unit) = 0).getD 0
    if grows then (least, run) else (rows, r * c / rows)
  let groups := ((range 17).map fun bytes => small.filter (·.1.2.2 = bytes)).filter (· ≠ [])
  let firsts := groups.map (·.scanl (fun size ((r, c, _), _) => size + r * pitch c) 0)
  let shared := firsts.map fun l =>
    let rows := ceilDiv l.getLast! run; (rows, roundUp (ceilDiv l.getLast! rows) (width.lcm (2 ^ 15)))
  let placed := large.mapIdx (fun part ((r, c, _), i) => (i, Placement.mk part 0 r c)) ++
    (groups.zip firsts).zipIdx.flatMap fun ((group, l), n) =>
      group.zipWith (fun ((r, c, _), i) start => (i, Placement.mk (large.length + n) start r (pitch c))) l
  ⟨stack, first, ceilDiv ((own ++ shared).map (·.1)).sum cards, own ++ shared,
    (range tensors.length).filterMap (lookup · placed), none⟩

/-- Any layout serves in which tensors fit their parts, and parts the runs, all in whole places. -/
def Kept.fits (k : Kept) (cards run width : ℕ) : Bool :=
  (k.parts.map (·.1)).sum ≤ cards * k.rows ∧ (∀ x ∈ k.parts, x.2 ≤ run ∧ width ∣ x.2) ∧
  ∀ t ∈ k.tensors, width ∣ t.first ∧ k.parts[t.part]?.any fun (rows, columns) => t.first + t.rows * t.pitch ≤ rows * columns

def Kept.place (k : Kept) := (k.stack, k.first, k.rows, k.parts)
def Kept.tiles (k : Kept) := (k.stack, k.first, k.rows, k.tiling.getD [])
def Stack.idle (s : Stack) : Bool := s.valued.isEmpty ∧ s.promised.isEmpty ∧ s.laid.isNone ∧ s.share.isNone ∧ !s.tested
def changeStack (i : ℕ) (f : Stack → Stack) : O Unit := modify fun x => { x with stack := x.stack.modify i f }
/-- Adds a x b x the tensor of that number; see RowClaim. -/
def Kept.claim (k : Kept) (number : ℕ) (a b : Arr) (onLimb : Option Arr := none) : O Unit := do
  let some t := k.tensors[number]? | throw "no such tensor"
  let lines := a.shape[1]!; let line := t.rows * t.pitch / lines
  require (lines ∣ t.rows * t.pitch ∧ b.size ≤ line ∧ (b.size = line ∨ lines = t.rows)) "lines"
  let x : RowClaim := ⟨k.place, t, ← define "weights on rows" a, ← define "weights on columns" (b.padded line),
    onLimb.elim (same · 0) fun w => (w [·])⟩
  modify fun s => { s with rowClaims := x :: s.rowClaims }
/-- It takes no more claims, and the next opening starts with it. -/
def Kept.close (k : Kept) : O Unit := modify fun s => { s with closing := s.closing ++ [k] }
/-- What the sum-check over columns left of the claims, as weights on (card, row, place). -/
def Kept.placeWeights (k : Kept) (left : List (RowClaim × Reduced)) (places width : ℕ) : P Leaf := do
  let c ← cards
  require (k.fits c (places * width) width ∧ left.all fun (x, _) => width ∣ x.b.size ∧ width ∣ x.tensor.first ∧
    k.parts[x.tensor.part]?.any fun (rows, columns) => x.tensor.first + x.a.shape[1]! * x.b.size ≤ rows * columns) "layout"
  let parts ← (k.parts.zip (k.parts.scanl (· + ·.1) 0)).zipIdx.mapM fun (((rows, columns), (firstRow : ℕ)), part) => do
    let terms ← (left.filter (·.1.tensor.part = part)).mapM fun (x, r) => do
      let high := x.b.size / width; let onHigh ← eqArray (r.points[1]!.drop (log2 width)) high
      pure fun card i : Ix => sum line < x.a.shape[1]!, h < high;
        same i (↑(x.tensor.first / width) + high * line + h) * r.coef * r.eq 0 card * x.a [card, line] * onHigh [h]
    let n := columns / width
    let w ← define "weights on places" (arr card < c, i < rows * n; total (terms.map (· card i)))
    pure fun card row place : Ix => sum r < rows, j < n; same row (firstRow + r) * same place j * w [card, n * r + j]
  define "weights on rows and places" (arr card < c, row < c * k.rows, place < places; total (parts.map (· card row place)))

/-- b x (the lines of a tensor under their weights), on (card, entry of a line). -/
def overColumns (cards : ℕ) (b : Arr) (limbs := 1) (onLimb : Ix → Ex := 1) : Summand :=
  { byCard := true, dims := [⟨cards, 0⟩, ⟨b.size, 0⟩, ⟨limbs, 0⟩], unknown := [([0, 1, 2], 1)]
    known := [([1, 2], fun i => b [i[0]!] * onLimb i[1]!)] }
/-- Takes its claims, or else one with the weights 0. Returns their summands over columns, and then those over places. -/
def Kept.claims (k : Kept) (places width limbs : ℕ) :
    O (List Summand × (List Reduced → List Coin → P (List (ℕ × Summand) × List (ℕ × Summand)))) := do
  if k.tiling.isSome then
    require (width = 512 ∧ limbs = 1 ∧ (← cards) * (512 * places) = 2 ^ 28) "tiles"
    let claims ← modifyGet fun s => let (own, tileClaims) := s.tileClaims.partition (·.place = k.tiles)
      (own.reverse, { s with tileClaims })
    return (claims.map (·.columns), fun left r =>
      return (← (claims.zip left).mapM fun (x, y) => x.next y r).unzip.map flatten flatten)
  let t := k.tensors[0]!; let c ← cards; let zero : RowClaim := ⟨k.place, t, ⟨[c, t.rows], 0⟩, ⟨[t.pitch], 0⟩, 0⟩
  let claims ← modifyGet fun s => let (own, rowClaims) := s.rowClaims.partition (·.place = k.place)
    (if own.isEmpty then [zero] else own.reverse, { s with rowClaims })
  pure (claims.map fun x => overColumns c x.b limbs x.onLimb, fun left _ =>
    return ([], [(0, .dense (← k.placeWeights (claims.zip left) places width))]))

/-- The summands that a step of an opening adds to a move, and what follows the move. -/
abbrev OpeningStep := List Summand × (List Reduced → O Unit)
/-- Two sum-checks, over columns and over places, give the closing oracles and the fold the same weights on a row's entries.
The second is part of the caller's move. The terms then move to the rows' values under these weights. -/
def reduceStack (i : ℕ) (closing : List Kept) (sheet : Sheet) : O OpeningStep := do
  let s := (← get).stack[i]!; let c ← cards; let places := s.oracle.code.length / (c * s.limbs * s.width)
  let tied := (← get).tie.isSome
  require (s.idle ∧ s.oracle.rows ≠ 0 ∧ places ≠ 0 ∧ !closing.isEmpty) "an opening is under way"
  hint "columns" (s, closing, (← get).rowClaims, (← get).tileClaims)
  changeStack i ({ · with blocks := [], onFold := none })
  let (columns, next) := (← closing.mapM (·.claims places s.width s.limbs)).unzip; let old := s.onFold.toList
  let all := old.map (fun _ => overColumns c (arr j < s.width; s.onWord j) s.limbs s.onLimb) ++ columns.flatten
  -- The limbs' rounds follow those of the longest columns.
  let longest := (all.map (log2 ·.dims[1]!.size)).foldl max 0
  let first ← moveAlive 1 (if s.limbs = 1 then all else all.map fun x => { x with dims := x.dims.set 2 ⟨s.limbs, longest⟩ })
    (least := log2 s.width)
  let onLimb ← eqArray ((first.point.drop longest).take (log2 s.limbs)) s.limbs
  let onWord ← eqArray (first.point.take (log2 s.width)) s.width
  let left := (columns.map length).splitLengths (first.left.drop old.length)
  let (tiled, new) := (← (next.zip left).mapM fun (f, x) => f x first.point).unzip
  hint "tiles" (s, closing.zip tiled, onLimb, onWord)
  let new := new.zipWith (· ++ ·) (← overTiles closing tiled)
  let old := (old.zip first.left).map fun (onFold, r) =>
    Summand.dense (arr card < c, f < 2, j < places; r.coef * r.eq 0 card * onFold f * s.onRun card j)
  require (!new.flatten.isEmpty) "no claim"; hint "places" (s, closing.zip new, onLimb, onWord)
  return (old ++ new.flatten.map (·.2), fun left => do
    let promised ← (closing.zip (new.zip ((new.map length).splitLengths (left.drop old.length)))).mapM fun (k, parts, own) => do
      let values ← sheet.add [k.rows]; hint "kept values" (s, k, values, left[0]!, onLimb, onWord)
      let w ← define "weights on values" <| arr row < c * k.rows; total <| (parts.zip own).map fun (((first : ℕ), _), r) =>
        sum j < r.weights[1]!.size; same row (first + j) * r.coef * r.eq 1 j
      pure (k, values, w)
    let onPlace ← eqArray (left[0]!.points.drop 2).reverse.flatten places
    let now ← get
    require (now.stack[i]!.idle ∧ now.stack[i]!.onFold.isNone ∧ now.tie.isSome = tied) "an opening is under way"
    changeStack i fun _ => { s with promised, onWord := (onWord [·]), onRun := fun card j => left[0]!.eq 0 card * onPlace [j]
                                    onLimb := (onLimb [·]), onFold := old.head?.map fun _ f => left[0]!.coef * left[0]!.eq 1 f })

/-- Two weights for each row. The fold that an oracle joins is fixed first, so each has a toss of its own. -/
def drawBlocks (codes : List Code) (oracles : List Kept) : P (List Block) := oracles.zipIdx.mapM fun (k, n) => do
  let p ← parameters
  if n > 0 then newWork p.work
  let count := p.cards * k.rows
  pure ⟨k.first, count, ← coins (2 * count) (apart := true) ((codes.map (·.mixRisk count)).sum + degreeRisk 2)⟩
/-- Room for both folds' columns from first on, n on each card. -/
def layFolds (o : Oracle) (blocks : List Block) (sheet : Sheet) (first n : ℕ) : O Secret := do
  let x ← sheet.add [2, n]; hint "fold runs" (o, blocks, first, n, x); pure x
/-- Adds rows whose values v are committed by now: F gains mix x rows, and the claim onFold x mix x (rows x b - v).
At the end the fold goes into the sheet. -/
def foldStack (i : ℕ) (sheet : Sheet) : O Unit := do
  let s := (← get).stack[i]!; let c ← cards; let code := s.oracle.code
  if s.valued.isEmpty ∧ s.blocks.isEmpty ∨ s.share.isSome then return
  require (s.laid.isNone ∧ s.oracle.rows ≠ 0 ∧ s.valued.all fun (k, _) => k.first + c * k.rows ≤ s.oracle.rows) "rows"
  let onFold ← s.onFold.getDM do pure (← coins 2).entry
  let blocks ← drawBlocks [code] (s.valued.map (·.1))
  for ((k, values), b) in s.valued.zip blocks do
    claim values fun v => -sum f < 2, row < k.rows, card < c; onFold f * b.coins (b.count * f + c * row + card) * v [card, row]
  changeStack i fun s => { s with valued := [], blocks := s.blocks ++ blocks, onFold }
  unless (← get).ending do return
  let lay := layFolds s.oracle (s.blocks ++ blocks) sheet
  let entries ← lay code.randomness (code.length / c)
  let w := foldedRows code entries (← lay 0 (code.randomness / c))
  changeStack i ({ · with laid := some (w, entries) })

/-- Ahead of the delegation point each fold's term moves to shares on (card, fold) of its value, which the sheet commits. -/
def shareFolds (sheet : Sheet) : O Unit := do
  let shares ← (← get).stack.toList.zipIdx.filterMapM fun (s, i) => s.onFold.mapM fun _ => do
    require (s.oracle.rows ≠ 0) "rows"
    let x ← sheet.add [2]; hint "shares" (s, x); pure (i, x)
  sheet.commit
  for (i, share) in shares do
    let s := (← get).stack[i]!
    require (s.idle ∧ s.onFold.isSome) "a fold is about to grow"
    claim share fun x => sum card < share.shape[0]!, f < 2; s.onFold.get! f * x [card, f]
    changeStack i ({ · with onFold := some 0, share })
  require ((← get).stack.all fun s => s.promised.isEmpty ∧ (s.onFold.isNone ∨ s.share.isSome)) "terms are left"
/-- Batches in that the shares add up to the fold's value. -/
def resumeFolds : O Unit := do for i in range (← get).stack.size do for share in (← get).stack[i]!.share do
  let onFold ← coins 2
  claim share fun x => -sum card < share.shape[0]!, f < 2; onFold f * x [card, f]
  changeStack i ({ · with onFold := onFold.entry, share := none })

/-- **The tie** commits the copy's pads, draws two points, and hears the answers there of the rows that have these pads and the
first table's entries. It comes before any row weights are drawn. -/
def tie (o : Oracle) : O Tie := do
  require ((← cards) ∣ o.rows ∧ (← get).tie.isNone ∧ (← get).stack.all (·.blocks.isEmpty)) "pads"
  hint "pads" o
  let [pads] ← commitWords "pads" [(o.rows / (← cards), o.code.randomness - o.code.padStart)] | throw "pads"
  let (rows, points) ← copyPoints [o.code.randomness + o.code.length, o.rows] (2 * errOutside prime o.rows o.code.decoded)
  let x : Tie := ⟨pads, points, ← send "answers of the copy" [2, o.rows] (cover := .copy points), rows⟩
  modify ({ · with tie := x }); pure x
/-- Batches in that the answers are right, under the row weights of the first fold, which w holds. -/
def Tie.batchIn (x : Tie) (o : Oracle) (blocks : List Block) (w : Secret) : O Unit := do
  let onPoint ← coins 2; let c ← cards; let code := o.code
  require (c * x.pads.places = o.rows ∧ code.padStart + x.pads.width = code.randomness) "pads"
  let onRow ← define "first fold" <| arr row < o.rows;
    total (blocks.map fun b => sum j < b.count; same row (b.first + j) * b.coins j)
  let powers ← define "powers" (arr e < code.randomness + code.length; sum z < 2; onPoint z * x.points.power e [z])
  addKnown (-sum z < 2, row < o.rows; onPoint z * onRow [row] * x.answers [z, row])
  x.pads.claim (arr card < c, j < x.pads.places; onRow [c * j + card]) none (arr e < x.pads.width; powers [code.padStart + e])
  claim w fun w => sum i < code.length; powers [code.randomness + i] * w [code.randomness + i, 0]
  x.pads.close

/-- Tests the committed fold at one set of positions of the whole tree, and at its outside points. The index has no tie. -/
def testStack (i : ℕ) : O Unit := do
  let s := (← get).stack[i]!; let c ← cards; let places := s.oracle.code.length / (c * s.limbs * s.width)
  for (w, entries) in s.laid do
    require (s.oracle.covered s.blocks ∧ s.oracle.rows ≠ 0 ∧ s.share.isNone ∧ (← get).ending ∧ !s.tested) "a row is never folded"
    changeStack i ({ · with blocks := [], laid := none, onFold := none, tested := true })
    claim entries fun x => sum f < 2, card < c, l < s.limbs, j < places, e < s.width;
      s.onFold.get! f * s.onRun card j * s.onLimb l * s.onWord e * x [card, f, s.width * (places * l + j) + e]
    let columns ← s.oracle.open
    let onPosition ← coins s.oracle.code.t (apart := true); let onPoint ← coins 2 (apart := true)
    s.oracle.test columns s.blocks w onPosition onPoint (← coins 2)
    if s.oracle.code.randomness > 0 then for x in (← get).tie do x.batchIn s.oracle s.blocks w
end Readable
