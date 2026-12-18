-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The operands of the two sum-checks that close the deferred terms. -/
import Prover.Mind
import Direct.QueryTerm
import Direct.Twins.Sumcheck
noncomputable section
namespace Readable.Direct.Deferred
variable [Setting]
/-- The term with f(row, number of the offset) for its table. -/
def read (x : QueryTerm.V) (f : ℕ → ℕ → F) : F :=
  overAll x.shape fun i => x.weight i * x.apart.elim 1 (· [x.offset i]) * f (x.row i) (x.offset i)
/-- The weights on (row, d), from the terms with their first rows. -/
def onTables (qs : Array Queries.V) (l : List (QueryTerm.V × ℕ)) (i : List ℕ) : F :=
  (l.map fun z => read (z.1.unpaged qs[z.1.stage]!) fun r b => if i = [z.2 + r, qs[z.1.stage]!.digit b] then 1 else 0).sum
def byCard (y : ℕ → F) (_ : ℕ) (i : List ℕ) : F := y (Setting.parameters.cards * i[1]! + i[0]!)
/-- The weights of terms on pages, by offset. -/
def onPages (q : Queries.V) (l : List QueryTerm.V) (b : ℕ) : F := (l.map fun x => read (x.unpaged q) fun _ a => if b = a then 1 else 0).sum
/-- A stage's D at the point p on d, and these weights. -/
def drawn (p : List CoinV) (z : Queries.V × List QueryTerm.V) (j : ℕ) : Values :=
  byCard (if j = 1 then onPages z.1 z.2 else fun b => eqAtV p (z.1.digit b)) j
abbrev Closes := (Queries.V × List QueryTerm.V) × List Summand.V
def onOffsets (l : List Closes) (p : List CoinV) (n : ℕ) : ℕ → Values := drawn p (l.flatMap fun z : Closes => z.2.map (·, z))[n]!.2.1
abbrev shown (Y : ℕ → ℕ → Values) (m : Mind) : Mind := m.operands fun n i _ => Y n i
at_hint "on tables" b : Array Queries × List (QueryTerm × ℕ) => shown fun _ _ => onTables b.1 b.2
at_hint "on offsets" b : List ((Queries × List QueryTerm) × List Summand) × List Coin => shown (onOffsets b.1 b.2)
end Readable.Direct.Deferred
