-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The switch of G's claim to the binary claim, and its end (spec/LONG.md, section 3). -/
import Protocol.Chain.Blocks
import Protocol.BinaryEnd
namespace Readable.Chain
open KL List

/-- Elements of G as pairs of words (last index). -/
structure WordsG where words : Leaf
def _root_.Readable.Leaf.wordsG (x : Leaf) : WordsG := ⟨x.id, x.shape ++ [2]⟩
/-- The term W x (a pair of words of a table under a binary root), which the caller owes. W's first index is the card. -/
structure Switched where
  (table : Hashed) (W : WordsG) (pair : List Ix → Ix)
/-- Groups of terms, each with the weights on the bits of its M_n (below), and the public term. -/
structure Switch where
  (groups : List (List Switched × WordsG)) (phi : WordsG)
/-- Weights and phi are bits on (bit, the element's index, word). -/
structure End where
  (spelled : List (Secret × Leaf)) (digits : Secret) (phi : Leaf)
/-- **The end.** All terms are weights times spelled bits. Batches in that the digits spell, for each j, the number of set bits
whose weight has bit j, that the lowest are the bits of phi, and that the digits are bits. -/
def endThird (x : End) : P Unit := do
  let c ← cards; let n := 128 / c
  let onNumber ← coins 128 (apart := true); let onLowest ← coins 128 (apart := true)
  let under (k : Coin) (bits : Leaf) (is : List Ix) := sum h < 2, bit < 64; k (64 * h + bit) * bits (bit :: is ++ [h])
  for (M, weights) in x.spelled do
    let w ← feed (← define "weights on bits" (arr i < 128, b < 128; under onNumber weights [i, b]))
    claim M fun x => sum card < c, i < n, b < 128; w [n * card + i, b] * x [card, i, b]
  let powers ← constants ((range 32).map (2 ^ ·))
  claim x.digits fun x => sum card < c, j < n;
    onLowest (n * card + j) * x [card, j, 0] - sum d < 32; onNumber (n * card + j) * powers [d] * x [card, j, d]
  addKnown (-(← feed (← define "phi under coins" (arr _i < 1; under onLowest x.phi []))) [0])
  areBits x.digits n 32
def overAllE (shape : List ℕ) (f : List Ix → ExE) : ExE := Ex.overAll shape f
def Switched.onWords (x : Switched) (eta : Ix → ExE) : P (Hashed × (Ix → Ix → ExE)) := do
  let bits := (← bitsOf "bits" x.W.words).asParities
  pure (x.table, fun card word => overAllE x.W.words.shape.tail.dropLast fun is => sumE h < 2, g < 2, bit < 64;
    -sameE word (2 * x.pair (card :: is) + h) * yPower h * eta (64 * g + bit) * bits (bit :: card :: is ++ [g]))
/-- The binary claim gains that the elements number M are right, under coins eta. -/
def weighGroup (M : ℕ) (terms : List Switched) : B Unit := do
  let eta ← laterCoinsE "eta" 128; let n := 128 / (← cards)
  weighSpelled M fun card i => eta (n * card + i)
  let weights ← terms.mapM (m := P) (·.onWords eta)
  for t in (terms.map (·.table)).eraseDups do
    weighWords t fun card word => totalE ((weights.filter (·.1 = t)).map (·.2 card word))
def weighGroups (groups : List (ℕ × List Switched × WordsG)) : B (List (Secret × Leaf)) :=
  groups.mapM fun (M, terms, onBits) => do weighGroup M terms; pure ((← get).spelled[M]!.bits, ← bitsOf "bits" onBits.words)
/-- **The switch.** In each group all pairs lo, hi have the same weights on their bits. M_n is the sum in E of lo + y hi over
the pairs whose weight has bit n. A sheet spells the M_n, and G's terms move to their bits. The caller owes the end. -/
def switch (x : Switch) (pieces : List Table) : B End := do
  let c ← cards; require (c ∣ 128) "cards"
  let sheet ← newSheet "switch"; let numbers ← x.groups.mapM fun y => do hint "switched" y.1; sheet.spell (128 / c)
  let digits ← sheet.add [128 / c, 32]; hint "counts" (digits, x)
  sheet.commit; fixed digits; work (← parameters).work
  let spelled ← weighGroups (numbers.zip x.groups)
  modify fun s => { s with done := pieces.map (·.asHashed) ++ s.done }
  hashTables [] (rootA := true)
  pure ⟨spelled, digits, ← bitsOf "bits" x.phi.words⟩
end Readable.Chain
