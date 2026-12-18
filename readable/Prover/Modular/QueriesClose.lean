-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Prover/QueriesClose modulo the prime of a late claim. -/
import Prover.Modular.Mind
import Modular.QueryTerm
import Modular.Twins.Sumcheck
noncomputable section
namespace Readable.Direct.Mod.Deferred
variable [Setting] {ω : World}
/-- The term with f(row, number of the offset) for its table. -/
def read (x : QueryTerm.V) (f : ℕ → ℕ → F) : F :=
  overAll x.shape fun i => x.weight i * x.apart.elim 1 (· [x.offset i]) * f (x.row i) (x.offset i)
/-- The weights on (row, d), from the terms with their first rows. -/
def onTables (qs : Array Queries.V) (l : List (QueryTerm.V × ℕ)) (i : List ℕ) : F :=
  (l.map fun z => read z.1 fun r b => if i = [z.2 + r, qs[z.1.stage]!.digit b] then 1 else 0).sum
def byCard (y : ℕ → F) (_ : ℕ) (i : List ℕ) : F := y (Setting.parameters.cards * i[1]! + i[0]!)
/-- For summand n, its stage's D at the point p on d. -/
def onOffsets (l : List (Queries.V × List Summand.V)) (p : List CoinV) (n : ℕ) : ℕ → Values :=
  byCard fun b => eqAtV p ((l.flatMap fun z : Queries.V × List Summand.V => z.2.map (·, z))[n]!.2.1.digit b)
abbrev shown (Y : ℕ → ℕ → Values) (m : Mind) : Mind := m.operands fun n i _ => Y n i
@[denM] theorem den_onTables {a : Array Queries × List (QueryTerm × ℕ)} {b} : den ω a b →
    den ω (hint "on tables" a) (V.ghost (shown fun _ _ => onTables b.1 b.2)) := fun _ => den_hint
@[denM] theorem den_onOffsets {a : List ((Queries × List QueryTerm) × List Summand) × List Coin} {b} : den ω a b →
    den ω (hint "on offsets" a) (V.ghost (shown (onOffsets (b.1.map fun z => (z.1.1, z.2)) b.2))) := fun _ => den_hint
end Readable.Direct.Mod.Deferred
