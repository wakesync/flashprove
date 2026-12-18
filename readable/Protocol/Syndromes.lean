-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The end of step 6: u has the folded syndromes and samples (spec/PROTOCOL.md, section 7). -/
import Protocol.Fold
import Protocol.Index
namespace Readable
open List

/-- Takes on u A + (the total weight) d under weights ζ and those of the samples, less what was sent of the samples.
The caller owes minus the fold of the committed syndromes, under onSide x ζ. -/
def weighSyndromes (A : Matrix) (room : ℕ) (f : Folded) (y : OneRow) (lanes : Outcome) : P (Leaf × Coin × Owed) := do
  work (← parameters).queryWork
  let ζ ← drawZeta A f.sides room; let onSide ← coins f.sides
  let weight ← define "total weight" <| arr ;
    sum row < f.lambda.size, card < f.onCard.size, lane < 32; f.lambda [row] * f.onCard [card] * f.onLane [lane]
  pure (ζ.zeta, onSide, ← batchInSums A f.sides ζ onSide (← minusSamples y lanes) y.weights weight)
/-- The table Y has w bits for each syndrome of each row, and z are its row values. -/
def minusSpelled (Y : Table) (w : ℕ) (f : Folded) (onSide : Coin) (z : Secret) : P Unit := do
  let rows := f.lambda.size; let c := f.onCard.size; let powers ← constants ((range w).map (2 ^ ·))
  let onBit ← define "on digits" <| arr k < rows * w; sum row < rows, b < w; same k (w * row + b) * f.lambda [row] * powers [b]
  claim z fun z => -sum side < f.sides, card < c, j2 < Y.J2, row < Y.rows;
    onSide side * f.onCard [card] * onBit [Y.rows * j2 + row] * z [c * side + card, 0, j2, row]
end Readable
