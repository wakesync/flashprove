-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of the last oracles. -/
import Prover.Mind
import Direct.Twins.OpenOracles
noncomputable section
namespace Readable.Direct.Mind
open KL Finset
variable [Setting]
local notation "c" => Setting.parameters.cards

/-- The inner product of the weights and the rows from row first on, one for each card. -/
def weighedRows (x : Oracle.V) (W : ArrV) (rows : Values) (first : ℕ) : F :=
  ∑ card ∈ range c, ∑ i ∈ range x.code.length, W [card, i] * rows [x.code.randomness + i, first + card]
/-- The products of the weights with both uniform rows g. -/
def maskedTotals (all : List Oracle.V) (W : List ArrV) (m : Mind) : Mind :=
  m.say fun h l => (all.zipWith (fun x W => weighedRows x W (m.rows x.word.id h) (c * (1 + l[0]!))) W).sum
/-- g + e M on (card, fold, column). -/
def shown (e : ℕ → F) (rows : Values) : Values := fun l => rows [l[2]!, c * (1 + l[1]!) + l[0]!] + e l[1]! * rows [l[2]!, l[0]!]
def shownRows (x : Oracle.V) (e : CoinV) (m : Mind) : Mind := m.say fun h => shown e (m.rows x.word.id h)

at_hint "masked totals" b : List Oracle × List Arr => maskedTotals b.1 b.2
at_hint "shown rows" b : Oracle × Coin => shownRows b.1 b.2
end Readable.Direct.Mind
