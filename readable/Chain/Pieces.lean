-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Pairs of words under binary roots, as elements of G. -/
import Direct.BinaryState
import KL.ThirdRules
noncomputable section
namespace Readable
open KL Finset Direct
local notation "𝔽" => Direct.F
def Direct.bitInG (x : 𝔽) : Gf := if x = 1 then 1 else 0
def Direct.unitG (b : ℕ) : Gf := if b < 127 then Gf.T ^ b else 0
namespace Hashed
variable (t : Hashed) (θ : Tabs 𝔽) (card p : ℕ)
/-- A place has so many columns of 32 pairs. -/
def slices : ℕ := t.J2 * t.rows / 128
def pairs : ℕ := 32 * (t.J1 * t.A * t.slices)
/-- Bit b of pair p = 32 column + s. -/
def pairBit (b : ℕ) : 𝔽 := let n := p / 32; if p < t.pairs then
  θ t.id [card, n / t.slices / t.A, n / t.slices % t.A, 128 * (n % t.slices) + 4 * (p % 32) + b / 32, b % 32] else 0
def weighed (w : ℕ → Gf) : Gf := ∑ b ∈ range 128, w b * bitInG (t.pairBit θ card p b)
def pair : Gf := t.weighed θ card p unitG
def pairE : E := spell (p := prime) 128 fun b => bitOf (t.pairBit θ card p b)
/-- What the masks mean. -/
def pool (masks : ℕ) (l : List ℕ) : Gf := open Classical in
  if InBox l [masks] then t.pair θ (l[0]! / t.pairs) (l[0]! % t.pairs) else 0
variable {t θ} in
theorem pairBit_congr {θ'} (e : θ' t.id = θ t.id) : t.pairBit θ' = t.pairBit θ := by unfold pairBit; rw [e]
end Hashed
end Readable
