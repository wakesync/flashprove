-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms deferred on the column queries of tables in pages (spec/HIDING.md, section 6, step 2). -/
import Protocol.Hiding.Labels
import Protocol.Queries
namespace Readable
open List

/-- The weights on a region's offsets are owed at the point r. Runs of groups share all but their last bits, so eq(r, offset) is
a product of one factor for the page and run, and one within the run. -/
def Region.offsetsByAddress (R : Region) (q : Queries) (r : List Coin) (terms : List QueryTerm) : P Addressed := classOnly do
  let some t := q.tables.find? (·.id = R.id) | throw "no such region"
  let pitch := t.blocks * block / q.g; let groups := t.A / q.g; let sides := q.sides
  let run := [pitch, groups, t.first / q.g, q.numbers / q.g].foldl Nat.gcd (2 ^ 40); let runs := pitch / run
  let form (x : Paged) := (x.name, x.pages, x.bits)
  require (1 < q.n / (run * sides) ∧ terms.all (form ·.paged.get!.1.page.get!.1 = form R.labels)) "other labels"
  let (low, high) := r.splitAt (log2 (run * sides))
  let low ← eqArray low (run * sides); let high ← eqArray high (q.n / (run * sides))
  let onPage ← define "weights on pages" (arr _i < 1, j < runs, page < t.J1; high [↑(t.first / q.g / run) + runs * page + j])
  let weights ← terms.mapM fun x => do
    let (copy, chunk) := x.paged.get!; let (labels, member) := copy.page.get!; let (first, chunks) := labels.members[member]!
    let onGroups ← define "weights on groups" <| arr _i < 1, group < groups, c < copy.whole.J1, side < sides;
      .overAll x.shape fun i => same (sides * group + side) (x.offset i) * same c (chunk i) * x.weight i
    let onChunks ← define "weights on chunks" <| arr i < 1, j < runs, c < copy.whole.J1;
      sum k < run, group < groups, side < sides; same (run * j + k) group * low [sides * k + side] * onGroups [i, group, c, side]
    pure fun i j a => chunks.over first fun address c => same a address * onChunks [i, j, c]
  pure ⟨R, onPage, ← define "weights on addresses" (arr i < 1, j < runs, a < 2 ^ R.labels.bits; total (weights.map (· i j a)))⟩
def offsetsByAddress (regions : List Region) (terms : List (QueryTerm × List Coin)) : D (List Addressed) := do
  let region (x : QueryTerm × List Coin) := (x.1.stage, x.1.paged.get!.1.queried.head!.table.id)
  (terms.map region).eraseDups.mapM fun i => do
    let own := terms.filter (region · = i)
    let some R := regions.find? (·.id = i.2) | throw "no such region"
    R.offsetsByAddress (← queriesOf i.1) (own.map (·.2)).head! (own.map (·.1))
end Readable
