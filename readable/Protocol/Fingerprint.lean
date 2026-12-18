-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Fingerprints hold a stage's decoded matrix to the words under binary roots (spec/PROTOCOL.md, section 5). -/
import Protocol.BinaryClaim
namespace Readable
open KL List

/-! ## Polynomials in y and x over the integers -/
/-- A step of the *reduction* takes a polynomial with so many coefficients to a smaller one, by adding up rectangles of
coefficients: (from where, to where, sizes). -/
abbrev ReductionStep := (ℕ × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ)
/-- Applies y^2 = y + x^61 and x^(64 k) = x^(4 k) + x^(3 k) + x^k + 1 (k a power of two), down to 2 x 64 coefficients. -/
def reduction (y x : ℕ) : (fuel : ℕ := 16) → List ReductionStep
  | 0 => []
  | fuel + 1 =>
    if y > 2 then ((y, x), [((0, 0), (0, 0), y - 1, x), ((y - 1, 0), (y - 2, 0), 1, x), ((y - 1, 0), (y - 3, 61), 1, x)]) ::
      reduction (y - 1) (x + 61) fuel
    else if x > 64 then
      let k := 2 ^ (log2 x - 7); let cut := max (64 * k) (x - 60 * k)
      ((y, x), ((0, 0), (0, 0), y, cut) :: [4, 3, 1, 0].map fun e => ((0, cut), (0, cut - 64 * k + e * k), y, x - cut)) ::
        reduction y cut fuel
    else []
/-- Bits for the numbers of the reduction, if the coefficients are at most this large. -/
def reducedWidth (y x largest : ℕ) : ℕ := (((reduction y x).map (·.2.length)).prod * largest).size
def Sheet.addPolynomial (sheet : Sheet) (y x : ℕ) : O Secret := return (← sheet.addShared (y * x)).part 0 [y, x]
/-- Adds minus the numbers R_0 to R_127 of the reduction of N, under these weights. -/
def minusReduction (N : Secret) (y x : ℕ) (onNumber : Coin) : P Unit := do
  let w ← define "weights" (arr j < 128; -onNumber j)
  let w ← define "weights on coefficients" (arr h < 2, i < 64; w [64 * h + i])
  let w ← (reduction y x).foldrM (init := w) fun ((y, x), parts) w => define "weights on coefficients" <| arr h < y, i < x;
    total (parts.map fun (a, b, m, n) => sum g < m, t < n; same h (a.1 + g) * same i (a.2 + t) * w [b.1 + g, b.2 + t])
  claim N fun N => sum h < y, i < x; w [h, i] * N [h, i]
/-- A point (y, x) mod p, behind more work since the degree is high: at most 5 in y and 383 in x. -/
def drawPoint : P Leaf := do work ((← parameters).work + 4); made "point" (← coins 2 (apart := true) (degreeRisk 388)) .points
/-- Adds minus a coin times N at the point. Returns the coin and the monomials there. -/
def minusPolynomial (N : Secret) (y x : ℕ) (point : Leaf) : P (Coin × Leaf) := do
  let coin ← coins; let monomials ← define "monomials" (arr h < y, i < x; point.power h [0] * point.power i [1])
  claim N fun N => -sum h < y, i < x; coin * monomials [h, i] * N [h, i]
  pure (coin, monomials)

/-! ## The fingerprint -/
/-- One weight for each value of: a within a run of 4096, the run, the pair of rows, the card, and (table, chunk). -/
structure Factors (α : Type) where
  (b1 b2 d c1 c2 : α)
def Factors.mapM {α β : Type} (k : Factors α) (f : α → P β) : P (Factors β) :=
  return ⟨← f k.b1, ← f k.b2, ← f k.d, ← f k.c1, ← f k.c2⟩
/-- b1 b2 on the places a < A. -/
def Factors.onPlace (k : Factors Leaf) (A : ℕ) : Arr := arr a < A;
  (sum run < A / 4096, i < 4096; same a (4096 * run + i) * k.b1 [i] * k.b2 [run]) +
  sum i < A % 4096; same a (↑(A / 4096 * 4096) + i) * k.b1 [i] * k.b2 [↑(A / 4096)]
/-- A table, the number of its first chunk and, if it is a copy, its queried places with the arrays that pick them. -/
structure Printed extends Table where
  (firstChunk : ℕ) (queried : List (Queried × Leaf))
def Factors.onChunk (k : Factors Leaf) (t : Printed) (card j1 j2 : Ix) : Ex := k.c1 [card] * k.c2 [t.firstChunk + t.J2 * j1 + j2]
structure Fingerprint where
  tables : List Printed
  /-- So many polynomials, with the 128 coefficients (first index) of y^h x^i, h < 2, i < 64. -/
  polynomials : Factors (ℕ × Leaf)
  (N parities halves : Secret := default) (point scale : Leaf := default)

/-- **Step 1.** Draws 0/1 polynomials. N is the sum of b1 b2 d c1 c2 x (a pair of rows, as a polynomial in x) in the integers. -/
def drawPolynomials (tables : List (Table × List Queried)) (bits : ℕ) : B Fingerprint := do
  let hashed := (← get).hashed; let c ← cards
  let tables ← tables.mapM fun (t, queried) => return (t, ← queried.mapM fun d => return (d, ← picks d))
  require (tables.all fun (t, queried) =>
    let held (x : Table) := x.asHashed ∈ hashed && 2 ∣ x.asHashed.rows && x.asHashed.rows ≤ t.rows
    2 ∣ t.rows && if queried.isEmpty then held t else t.J2 = 1 && queried.all fun (d, picks) =>
      held d.table.toTable && d.first + d.count ≤ t.places && picks.shape[0]! / d.count ∣ c) "no root holds the words"
  work bits
  let firsts := (tables.map (·.1.chunks)).scanl (· + ·) 0; let most (f : Table → ℕ) := (tables.map (f ·.1)).foldl max 0
  let sizes : Factors ℕ := ⟨4096, ceilDiv (most (·.A)) 4096, most (·.rows) / 2, c, firsts.getLast!⟩
  let polynomials ← sizes.mapM fun n => do
    pure (n, ← made "coin bits" (← strings (roundUp n 32 / 2) (.strings 2) (1 / 2 ^ 128)) (.lanes (roundUp n 32)))
  pure { tables := tables.zipWith (fun (t, queried) first => ⟨t, first, queried⟩) firsts, polynomials }
/-- A stage's fingerprint holds hashed tables to their own words, and the copy of hashed tables to its sources' words. -/
def drawFingerprint (tables : List Placed) (copies : List Copy) : B (Option Fingerprint) :=
  let printed := tables.filterMap fun t => match copies.find? (·.pieces.id = t.id) with
    | some copy => if copy.source.isNone then some (copy.whole, copy.queried) else none
    | none => if t.hashed then some (t.toTable, []) else none
  if printed.isEmpty then pure none else do some <$> drawPolynomials printed (← parameters).bitsWork
/-- **Step 2.** The sheet takes N's 6 x 384 coefficients, and the parities and halves of its reduction. The halves get a range. -/
def Fingerprint.layNumbers (f : Fingerprint) (sheet : Sheet) : O Fingerprint := do
  let c ← cards; let width := reducedWidth 6 384 (128 ^ 5 * 32 * c * (f.tables.map fun t => t.places * t.rows).sum)
  require (c ∣ 128 ∧ 0 < width ∧ width ≤ 126) "halves"
  hint "N" f; let N ← sheet.addPolynomial 6 384
  let parities ← sheet.add [128 / c, 1]; hint "parities" (f, parities)
  let halves ← sheet.add [128 / c, 1]; hint "halves" (f, halves)
  bound sheet halves width; pure { f with N, parities, halves }
def Fingerprint.lay (f : Fingerprint) (sheet : Sheet) : B Fingerprint := do let f ← f.layNumbers sheet; sheet.holdToEnd; pure f
/-- Once the sheet is committed: the point for step 3 and the challenge in E for step 4. -/
def Fingerprint.drawPoint (f : Fingerprint) : P Fingerprint := do
  fixed f.N; fixed f.parities; fixed f.halves
  let point ← Readable.drawPoint; let coin ← drawE "scale" 1 riskE (.strings 0)
  newWork (← parameters).work
  pure { f with point, scale := ← defineWords "scale" (arrE ; coin.asElements [0]) }

/-- onPlace and onChunk in E. -/
def Factors.onPlaceE (k : Factors LeafE) (A : ℕ) : ArrE := arrE a < A;
  (sumE run < A / 4096, i < 4096; sameE a (4096 * run + i) * k.b1 [i] * k.b2 [run]) +
  sumE i < A % 4096; sameE a (↑(A / 4096 * 4096) + i) * k.b1 [i] * k.b2 [↑(A / 4096)]
def Factors.onChunkE (k : Factors LeafE) (t : Printed) (card j1 j2 : Ix) : ExE :=
  k.c1 [card] * k.c2 [t.firstChunk + t.J2 * j1 + j2]
/-- The terms on a table's own words or, for a copy, on its sources' words at the queried places. -/
def Printed.onWords (t : Printed) (k : Factors LeafE) (scale : ExE) : P (List (Hashed × RootTerm)) := do
  let c ← cards; let onA ← defineE "on a" (k.onPlaceE t.A)
  let onChunk (onCard : LeafE) (card j1 j2 : Ix) := scale * onCard [card] * k.onChunkE t card j1 j2
  if t.queried.isEmpty then return [(t.asHashed, .mk (byBlock := none) (k.d [·]) fun onCard => do
    let w ← defineE "over the cards" (arrE j1 < t.J1, j2 < t.J2; sumE card < c; onChunk onCard card j1 j2)
    pure fun j1 a j2 => w [j1, j2] * onA [a])]
  return t.queried.map fun (draw, picks) => (draw.table.asHashed, .mk (byBlock := none) (k.d [·]) fun onCard => do
    let source := draw.table; let sides := picks.shape[0]! / draw.count
    let w ← defineE "over the cards" <|
      arrE side < sides, j1 < t.J1, j2 < 1; sumE card < c / sides; onChunk onCard (c / sides * side + card) j1 j2
    let w ← defineE "on a side's places" <|
      arrE side < sides, q < t.places; sumE j1 < t.J1, a < t.A; sameE q (t.A * j1 + a) * w [side, j1, 0] * onA [a]
    pure fun j1 a j2 => sumE side < sides, d < draw.count; w [side, draw.first + d] *
      picks.asParities [draw.count * side + d, digits [(side, sides), (j1, source.J1), (a, source.A), (j2, source.J2)]])
/-- **Step 4.** In E, the same sum over the words is the element that the parities spell. The sources have all their terms. -/
def Fingerprint.weighWords (f : Fingerprint) : B Unit := do
  let k ← f.polynomials.mapM fun (n, bits) => defineE "coin bits" (arrE j < roundUp n 32; bits.asColumns [j])
  let terms ← f.tables.flatMapM (m := P) (·.onWords k (-f.scale.asElements []))
  modify fun s => { s with terms := terms ++ s.terms, parities := s.parities ++ [(f.parities, f.scale)],
                           done := f.tables.flatMap (·.queried.map (·.1.table.asHashed)) ++ s.done }
/-- **Step 3.** Batches in that N at the point is the sum there, and that R = parities + 2 halves. Returns the terms that the
caller owes, by table: weights on (card, j1, j2), on rows, on a and on lanes. The verifier evaluates the polynomials itself,
and feeds them to the circuit in the given order. -/
def Fingerprint.test (f : Fingerprint) (order : Factors Leaf → List Leaf) : P (List (Table × Arr × Leaf × Leaf × Arr)) := do
  let c ← cards; let n := 128 / c
  require (c ∣ 128) "cards"
  let (coin, monomials) ← minusPolynomial f.N 6 384 f.point
  let k ← f.polynomials.mapM fun (n, bits) =>
    define "coin bits at the point" (arr j < n; sum h < 2, i < 64; bits [64 * h + i, j] * monomials [h, i])
  for x in order k do discard (feed x)
  let onNumber ← coins 128 (apart := true)
  minusReduction f.N 6 384 onNumber
  claim f.parities fun x => sum card < c, i < n; onNumber (n * card + i) * x [card, i, 0]
  claim f.halves fun x => sum card < c, i < n; 2 * onNumber (n * card + i) * x [card, i, 0]
  f.tables.mapM fun t => do
    let forms := (t.queried.head?.elim t.toTable (·.1.table.toTable)).coded; let rows := (t.words forms).rows
    let onRow ← define "on rows" <|
      arr row < rows; sum pair < rows / 2, half < 2; same row (2 * pair + half) * coin * k.d [pair] * monomials [0, 32 * half]
    let onRow ← if forms.isEmpty then pure onRow else t.onPlanes forms onRow
    pure (t.toTable, arr card < c, j1 < t.J1, j2 < t.J2; k.onChunk t card j1 j2, onRow, ← define "on a" (k.onPlace t.A),
      arr lane < 32; monomials [0, lane])

/-- Root C also takes masks for the next closing, or in the last stage for those at the end. -/
def layRootC (f : Option Fingerprint) (sheet : Sheet) (last : Bool) : B (Option Fingerprint) := do
  let f ← f.mapM (·.lay sheet)
  if last ∨ (← get).masks.length < (← get).closings then
    let masks ← sheet.addMasksE (if last then 8 else 1) 2; modify fun s => { s with masks := s.masks ++ masks }
  pure f
/-- In a stage, the terms on the tables are claims on new row values. -/
def Fingerprint.rowClaims (f : Fingerprint) : P (List (Table × RowValues)) := do
  (← f.test fun k => [k.b1, k.b2, k.d, k.c2, k.c1]).mapM fun (t, onChunk, onRow, onA, onLane) => do
    let x ← t.newRowValues (onA [·]) (onLane [·])
    claim x.z fun z => .overAll onChunk.shape fun chunk => sum row < t.rows; onChunk chunk * onRow [row] * z (chunk ++ [row])
    pure (t, x)
def Fingerprint.claimOnRows (f : Fingerprint) : B (List (Table × RowValues)) := do f.weighWords; f.rowClaims
def Fingerprint.wordClaims (f : Fingerprint) (words : Words) : O Unit := do
  for (t, onChunk, onRow, onA, onLane) in ← f.test fun k => [k.d, k.c2, k.c1, k.b1, k.b2] do
    words.claim (arr card < onChunk.shape[0]!, q < t.places;
        sum j1 < t.J1, a < t.A; same q (t.A * j1 + a) * onChunk [card, j1, 0] * onA [a])
      none (arr w < t.rows * 32; sum row < t.rows, lane < 32; same w (32 * row + lane) * onRow [row] * onLane [lane])
/-- The last copy is plain words, and has a fingerprint of its own, drawn after work, not bitsWork. -/
def lastFingerprint (copy : Copy) (words : Words) : B Unit := do
  let sheet ← newSheet "fingerprint"
  let f ← (← drawPolynomials [(copy.whole, copy.queried)] (← parameters).work).lay sheet
  sheet.commit
  let f ← f.drawPoint; f.weighWords; f.wordClaims words
end Readable
