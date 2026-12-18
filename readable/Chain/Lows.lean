-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The low parts of weights, under limbs. -/
import Chain.Implied
noncomputable section
namespace Readable.Chain
open Direct Finset Model
def lowOf (v : Values) (x : Pair) (j : ℕ) : ℕ := (v [x.layer, x.head, x.row, x.key, j]).val
variable [M : Far]
theorem Pairs.low_le (P : Pairs) (x j) : P.low x j ≤ largest KL.Far.curve := by
  unfold low; split; swap; · simp
  rcases P.label .. with _ | n <;> simp only [Option.elim]; · simp
  split; swap; · simp
  exact (by decide +kernel : ∀ n < 256, KL.Far.curve.getD n 0 ≤ largest KL.Far.curve) _ (Nat.mod_lt _ (by decide))
omit M in
theorem curve_le : largest KL.Far.curve ≤ 2 ^ 12 := by decide +kernel
theorem lowOf_lows (P : Pairs) : lowOf P.lows = P.low := funext₂ fun x j =>
  ZMod.val_cast_of_lt (((P.low_le x j).trans curve_le).trans_lt (by decide))
variable (low : Pair → ℕ → ℕ) (limbs : Values) (card unit : ℕ)
/-- Over the rows of a band, for limb k. -/
def byRows (k band key : ℕ) : ℕ := ∑ m ∈ range g, ∑ j ∈ range curves.flatten.length,
  (limbs [m, j, k]).val * low ⟨unit % layers, M.cards * (unit / layers) + card, g * band + m, key⟩ j
def byPieces (band key : ℕ) : ℕ := ∑ k ∈ range 3, 2 ^ (42 * k) * byRows low limbs card unit k band key
end Readable.Chain
