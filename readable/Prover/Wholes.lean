-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of ring and chain. -/
import Direct.Twins.Sheet
import Direct.Twins.Matrix
import Direct.Twins.Table
import Direct.StageRingEnd
import Direct.StageChainMath
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
instance : Plain Readable.Whole := {}
twin_structure Chain
variable [Setting]
def _root_.Readable.Chain.V.sifting (x : Chain.V) (cards : ℕ) : Sifting F :=
  ⟨(x.B1 [·]), (x.B2 [·]), (x.B3 [·]), (x.B4 [·]), cards, x.periods, x.rows, x.chunks⟩
def twoValues (f g : ℕ → ℕ → ℕ → F) (i : ℕ) (l : List ℕ) : F := if i = 0 then f l[0]! l[1]! l[2]! else g l[0]! l[1]! l[2]!
namespace Mind
local notation "c" => Setting.parameters.cards
/-- Tensor i is operand i of summand 0, on (card, run, row, column). -/
def ringSums (ys : List Whole) (b : List LeafV) (reach : ℕ) (m : Mind) : Mind := m.say fun h l =>
  let x := Ring.honestOn ys (fun i card run row column => m.operand 0 i h [card, run, row, column]) (b[0]! [·]) (b[1]! [·]) (b[2]! [·])
    reach (l[1]! / 27) l[0]! (32 * (l[1]! % 27) + l[2]!)
  if Small (Ring.most ys reach) x then x else 0
/-- A stage's tables, chunk by chunk. -/
def stacked (m : Mind) (h : Hid) (card chunk row a lane : ℕ) : F := m.get "stage" 0 h [card, chunk, row, a, lane]
def upperChain (x : Chain.V) (g4 g3 : CoinV) (m : Mind) : Mind := m.operands fun _ i h =>
  twoValues ((x.sifting c).upper (m.stacked h) g3) ((x.sifting c).upperBits g4) i
def lowerChain (x : Chain.V) (y : Reduced.V) (g3 : CoinV) (m : Mind) : Mind := m.operands fun _ i h => let eq := Reduced.eq.V y
  twoValues ((x.sifting c).lower (m.stacked h) (Reduced.coef.V y 0) (eq 0) (eq 1)) ((x.sifting c).lowerBits (eq 2) g3) i
at_hint "sums" b : Secret => fun m => m.fill b m.next
at_hint "ring sums" b : List Whole × List Leaf × ℕ => ringSums b.1 b.2.1 b.2.2
at_hint "upper chain" b : Readable.Chain × Coin × Coin => upperChain b.1 b.2.1 b.2.2
at_hint "lower chain" b : Readable.Chain × Reduced × Coin => lowerChain b.1 b.2.1 b.2.2
end Mind
end Readable.Direct
