-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the arrays and tables of the run mean. -/
import Chain.Nets
import Chain.Pieces
import Third.Bracket
noncomputable section
namespace Readable.Chain
open Finset KL Direct
local notation "𝔽" => Direct.F
twin_structure Exponents
variable [Setting] [M : Far]
def logsBy (limbs bases : Values) (t : ℕ → ℕ → ZMod ell) : Logs :=
  ⟨(halvesOf bases [·]), limbs, fun r a => if a = 0 then t r 0 else if r % pushes = 0 then t r 1 else 0⟩
def Exponents.V.logs (x : Exponents.V) : Logs := logsBy x.limbs x.bases fun r a =>
  if a = 0 then halvesOf x.t [r / pushes, r % pushes] else halvesOf x.other [r / pushes]
/-- Entry e lies on this card at this place. -/
def cardOfEntry (e : ℕ) : ℕ := e / 64 % M.cards
def placeOfEntry (e : ℕ) : ℕ := 64 * (e / 64 / M.cards) + e % 64
/-- The table of row m, in the pieces of a push. -/
def tableIn (groups : List Table.V) (θ : Tabs 𝔽) (m e : ℕ) : Gf :=
  (Table.asHashed.V groups[m / 32]!).pair θ (cardOfEntry e) (32 * placeOfEntry e + m % 32)
def Logs.added (L : Logs) (h : (i m e : ℕ) → Gf) : Gf := ∑ r ∈ range rounds, L.adds r (h (r % pushes) (r / pushes))
/-- The ends. -/
def endsIn (T : Tiling) (Y : List Table.V) (θ : Tabs 𝔽) (c : Spot) : Gf := along (T.lots.zip Y)
  (fun q i => (Table.asHashed.V q.2).pair θ c.1 (page * (q.1.pages * c.2.1 + i) + c.2.2.2)) c.2.2.1
def Tabular : Prop := ∀ i < pushes, ∀ n ∈ lengths i, 64 * M.cards ∣ n
end Readable.Chain
