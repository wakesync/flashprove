-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of the queries with houses. -/
import Prover.Mixed
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {ω : World}
/-- The entries of a tenant's honest copy. -/
def _root_.Readable.Copy.V.copiedBy (k : Copy.V) (q : Queries.V) (θ : Tabs F) : Values := let d := k.queried.head!
  let t := d.table.toTable; let G := d.count / (t.J1 * t.J2)
  clip (k.whole.slab.shape cardCount) fun l => let x := k.whole.A * l.getD 1 0 + l.getD 2 0
    k.source' q θ d (x / G / t.J2) (x / G % t.J2) (x % G) (l.getD 0 0) (l.getD 3 0) (l.getD 4 0)
namespace Mind
def tenantCopies (q : Queries.V) (houses : List House.V) (m : Mind) : Mind :=
  m.tablesOf fun id h => ((houses.flatMap (·.copies)).find? (·.whole.id = id)).map (·.copiedBy q (m.tabs h))
@[den] theorem den_tenantCopies {a : Queries × List House} {b} : den ω a b →
    den ω (hint "copies of tenants" a) (V.ghost (tenantCopies b.1 b.2)) := fun _ => den_hint
end Mind
end Readable.Direct
