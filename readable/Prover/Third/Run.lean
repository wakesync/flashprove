-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The operands of steps 5 and 7 of the run. -/
import Third.Terms
import Chain.RunNames
noncomputable section
namespace Readable.Direct.Thd
open KL hiding Lot
open Finset Readable.Chain Thd.Chain Thd.Sumcheck
variable [Setting] [M : Far]
local notation "c" => M.cards
/-- The tables on (card, m, run, word), from run start on. -/
def tablesFrom (groups : List Table.V) (start : ℕ) : Load Values := fun θ l =>
  if l[1]! / 32 < groups.length then tableIn groups θ l[1]! (64 * (c * (start + l[2]!) + l[0]!) + l[3]!) else 0
@[denT] theorem den_tables {ω} {a : List Table × List ℕ} {b} : den ω a b →
    den ω (hint "tables" a) (V.operands fun n _ => tablesFrom b.1 b.2[n]!) := fun _ => den_think
variable {ω : World}
/-- The ends of a table under weights, by place. -/
def byPlace (q : Table.V × OnValues.V) : Load Values := fun θ l => let ns := q.2.1.map Arr.size.V
  overAll ns fun j => OnPages.entry.V q.2.1 j * (Table.asHashed.V q.1).pair θ j[0]! (page * (ns[2]! * j[1]! + j[2]!) + l[0]!)
def spread (terms : List (Table.V × List OnValues.V)) : List (Table.V × OnValues.V) := terms.flatMap fun q => q.2.map (q.1, ·)
omit M in
@[denT] theorem den_byPlace {a : List (Table × List OnValues)} {b} : den ω a b → den ω (hint "ends by place" a)
  (V.operands fun n _ => ((spread b).map byPlace).getD n 0) := fun _ => den_think
@[denT] theorem den_byBit {a : List OnBits} {b} : den ω a b → den ω (hint "sums by bit" a)
  (V.operands fun n _ => (b.map fun x θ l => x.byBit θ l[0]! l[1]!).getD n 0) := fun _ => den_think
@[denT] theorem den_ends {a : Chain.Tiling × List Table} {b} : den ω a b → den ω (valued "ends" a) (endsIn b.1 b.2) :=
  fun _ => trivial
end Readable.Direct.Thd
