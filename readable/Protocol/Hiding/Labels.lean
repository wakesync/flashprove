-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Regions, pages and their labels (spec/HIDING.md, section 6). -/
import Protocol.Matrix
import Protocol.Table
import Protocol.Hiding.Words
namespace Readable
open List

/-- A table of public size, with 256 rows and shape (pages, A, 1). A page holds one chunk of one member, or is blank.
Each member has a subcube of addresses, and the blank pages share one more address. A page's label is its address. -/
structure Region extends Table where
  (members : List Table) (labels : Paged)
deriving Inhabited
def pageRows : ℕ := 256
def Chunks.room (x : Chunks) : ℕ := (x.bounds.map (2 ^ log2 ·)).prod
/-- The largest subcubes come first. -/
def addresses (pages : ℕ) (chunks : List Chunks) : Paged :=
  let rooms := chunks.map (·.room); let all := rooms.zipIdx
  let bases := all.map fun x => ((all.filter fun y => x.1 < y.1 ∨ x.1 = y.1 ∧ y.2 < x.2).map (·.1)).sum
  ⟨"", pages, log2 (rooms.sum + 1), rooms.sum, bases.zip chunks⟩
/-- The labels are words of this form: on (page, bit), a one-hot of the bit. -/
def newRegion (members : List Table) (pages : ℕ) (hashed : Bool) : P Region := classOnly do
  require (0 < pages * (← cards) ∧ pages < prime ∧ members.all fun t => t.rows ≤ pageRows ∧ 2 ∣ t.rows ∧ t.hashed = hashed ∧
    t.paged.get!.bounds.prod = t.chunks ∧ 0 < t.rows) "a table doesn't fit a page"
  let form := addresses pages (members.map (·.paged.get!))
  let some labels := (← parameters).forms.find? ({ · with name := "" } = form) | throw "labels"
  pure { id := ← fresh, name := "pages", J1 := pages, A := members.head!.A, J2 := 1, slots := pageRows, width := 1, hashed
         keepsChunks := !hashed, members, labels }
/-- The copy of a region has the same labels. Its members are the copies of the source's, with all rows of a page. -/
def Region.copy (R : Region) (c : Copy) : P (Region × List Copy) := classOnly do
  require (c.pieces.J2 = 1 ∧ c.whole.width = 1 ∧ c.whole.align = 4) "pages in pieces"
  let copies ← R.members.zipIdx.mapM fun ((t : Table), i) => do
    let own : Table :=
      { t with id := ← fresh, name := "copy of " ++ t.name, J1 := t.chunks, A := c.whole.A, J2 := 1, align := pageRows }
    pure (Copy.mk own own t c.queried (R.labels, i))
  pure ({ R with toTable := c.whole, members := copies.map (·.whole) }, copies)
def Region.overChunks (R : Region) (i : ℕ) : (Ix → Ix → Ex) → Ex := let (first, x) := R.labels.members[i]!; x.over first
/-- The term weights x M, where M(.., address) is the sum of onPage(.., page) over the pages with this label. -/
structure Addressed where
  (region : Region) (onPage weights : Leaf)
end Readable
