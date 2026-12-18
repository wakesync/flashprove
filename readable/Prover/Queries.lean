-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of the copies. -/
import Prover.Mind
import Direct.QueryTerm
noncomputable section
namespace Readable.Direct.Mind
variable [Setting]
/-- The copies join the tables. -/
def copies (q : Queries.V) (all : List Copy.V) (m : Mind) : Mind :=
  let table id h := (all.find? (·.whole.id = id)).elim (m.get "table" id h) fun c => c.copied q fun n => m.get "table" n h
  { m with get := Function.update m.get "table" table }
at_hint "copies" b : Queries × List Copy => copies b.1 b.2
end Readable.Direct.Mind
