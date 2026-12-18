-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The end of the binary claim (spec/PROTOCOL.md, section 5). -/
import Protocol.Fingerprint
namespace Readable
open KL List

/-- All roots close, and then the roots of their folded rows, until one short row is left. -/
def foldAllRoots : B FoldedRoot := do
  let c ← cards
  let mut folded ← foldRoots
  require (← get).roots.isEmpty "a binary root is never opened"
  for _ in range 8 do
    if folded.length > 1 ∨ c * (folded.map (·.root.length)).sum > 2 ^ 13 then commitWithFolded [] folded; folded ← foldRoots
  let [last] := folded | throw "no last root"
  pure last
/-- The verifier evaluates the row's weights at the point of the last sum-check, which goes over (card, i). -/
def lastWeights (row length : ℕ) (weights : RowWeights) (x : OutcomeE) : B Unit := do
  let (onColumn, high) := x.point.splitAt (log2 length)
  let (onCard, rest) := high.splitAt (log2 (← cards))
  let w ← defineE "value of all weights" (arrE ; x.factor * (← eqE rest) [0] * (← weights (← eqE onCard) onColumn) [])
  let all ← eqE x.point
  weighSpelled row fun card i => w [] * all [2 ^ log2 length * card + i]
def weighLastRow (row : ℕ) (masks : ℕ × ℕ) (length : ℕ) (weights : RowWeights) : B Unit := do
  require (log2 length + log2 (← cards) ≤ 15) "the last row is too long"
  lastWeights row length weights (← maskedSumcheckE masks 5 (← parameters).work)
/-- The bits of the last row go into a sheet, with masks for a last sum-check in 5 x 3 variables. -/
def closeRoots : B Unit := do
  let last ← foldAllRoots
  let sheet ← newSheet "folds"
  hint "folded rows" [last]
  let row ← sheet.spell last.root.length
  let [masks] ← sheet.addMasksE 1 5 | throw "masks"
  sheet.commit
  let [(length, weights)] ← openRoots [last] | throw "no last root"
  hint "last row" (last, length, weights)
  weighLastRow row masks length weights

/-- Batches in x^2 = x for every entry. -/
def areBits (x : Secret) (n width : ℕ) : P Unit := do
  let c ← cards
  let onNumber ← coinsByCard [n]; let onBit ← coins width
  let w (x : List Ix → Ex) := sum card < c, i < n, b < width; onNumber [card, i] * onBit b * x [card, i, b]
  claim x w 2; claim x (-w ·)
/-- Batches in that T is the sum, at a point; that the digits spell the reduction and the lowest are phi's;
and that the digits and all F_i are bits. -/
def testEnd (T digits : Secret) (width : ℕ) (spelled : List Spelled) (parities : List (Secret × Leaf)) (phi : Leaf) : P Unit := do
  let c ← cards; let n := 128 / c
  require (c ∣ 128 ∧ 0 < width ∧ width ≤ 126) "digits"
  let point ← drawPoint
  newWork (← parameters).work
  let (coin, monomials) ← minusPolynomial T 3 128 point
  let onBit ← define "on bits" (arr j < 128; sum h < 2, i < 64; same j (64 * h + i) * monomials [h, i])
  let atPoint (w : Leaf) : P Leaf := do
    let bits ← bitsE w; define "weights at the point" ⟨w.shape.dropLast, fun is => sum j < 128; onBit [j] * bits (is ++ [j])⟩
  for F in spelled do
    let m := F.bits.shape[1]!
    let w ← defineWords "weights on bits of elements" (arrE card < c, i < m; totalE (F.weights.map (· card i)))
    let w ← feed (← atPoint w)
    claim F.bits fun x => sum card < c, i < m, j < 128; coin * w [card, i] * onBit [j] * x [card, i, j]
  let scales ← parities.mapM fun q => atPoint q.2
  let scales ← feed (← define "scales at the point" (arr k < scales.length; total (scales.mapIdx fun i x => same k i * x [])))
  for ((F, _), k) in parities.zipIdx do
    claim F fun x => sum card < c, i < n; coin * scales [k] * onBit [n * card + i] * x [card, i, 0]
  let onNumber ← coins 128 (apart := true); let onLowest ← coins 128 (apart := true)
  let powers ← constants ((range width).map (2 ^ ·))
  minusReduction T 3 128 onNumber
  claim digits fun x => sum card < c, i < n;
    (sum b < width; onNumber (n * card + i) * powers [b] * x [card, i, b]) + onLowest (n * card + i) * x [card, i, 0]
  let phi ← bitsE phi
  addKnown (-(← feed (← define "phi under coins" (arr _i < 1; sum j < 128; onLowest j * phi [j]))) [0])
  let all := (digits, n, width) :: spelled.map (fun F => (F.bits, F.bits.shape[1]!, 128)) ++ parities.map (·.1, n, 1)
  for (x, m, w) in all do areBits x m w
/-- The claim now reads: the sum of w_i F_i is phi, each F_i being 128 bits in an open sheet. A sheet takes T, that sum over
the integers (3 x 128 coefficients), and the digits of its reduction. In E, -phi = phi, so the public terms are phi. -/
def endBinary (first : P Unit := pure ()) : B Unit := do
  closeRoots; first
  let c ← cards; let spelled := (← get).spelled.toList; let parities := (← get).parities
  require ((← get).terms.isEmpty ∧ (← get).roots.isEmpty ∧ c ∣ 128) "terms are left"
  for F in spelled do fixed F.bits
  modifyThe Oracles ({ · with spare := none })
  let sheet ← newSheet "values"
  hint "T" (spelled, parities)
  let T ← sheet.addPolynomial 3 128
  let width := reducedWidth 3 128 (128 ^ 2 * (parities.length + c * (spelled.map (·.bits.shape[1]!)).sum))
  let digits ← sheet.add [128 / c, width]
  hint "digits of T" (digits, spelled, parities)
  sheet.commit
  testEnd T digits width spelled parities (← absorbE 0)
  for sheet in (← get).held do sheet.release
  modify ({ · with known := [], spelled := #[], parities := [], masks := [], held := [] })
end Readable
