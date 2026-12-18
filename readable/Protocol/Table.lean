-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables of bits, their copies and their numbered places (spec/PROTOCOL.md, sections 2 and 7). -/
import Protocol.Transcript
namespace Readable

/-- An affine combination of the planes of one entry. -/
structure Form where
  coefs : List (ℕ × ℚ)
  const : ℚ := 0
deriving Inhabited, DecidableEq
def Form.coef (f : Form) (plane : ℕ) : ℚ := (f.coefs.lookup plane).getD 0
/-- An entry constraint: these products of two forms add up to 0. -/
abbrev EntryRule := List (Form × Form)

/-- Bits on (card, place, row, lane). A place is (j1, a, j2), its chunk (j1, j2); a row is (slot, plane); there are 32 lanes. -/
structure Table where
  id : ℕ
  name : String
  (J1 A J2 slots width : ℕ)
  rules : List EntryRule := []
  /-- So many last planes are 0. -/
  zeros : ℕ := 0
  align : ℕ := 4
  /-- Whether a binary root holds it. If not, it is prescribed. -/
  hashed : Bool := false
  /-- Whether its copy has the same j1. -/
  keepsChunks : Bool := false
  /-- If set, its chunks lie in pages. -/
  paged : Option Chunks := none
  /-- Protocol/Floats: forms that fix the planes, if a binary root holds only these; whether it only serves other tables. -/
  (coded : List Form := []) (aside : Bool := false)
deriving Inhabited
def Table.cut (t : Table) := ([t.id, t.J1, t.A, t.J2, t.slots, t.width, t.align, t.hashed.toNat], t.rules, t.paged)
def Table.places (t : Table) : ℕ := t.J1 * t.A * t.J2
def Table.chunks (t : Table) : ℕ := t.J1 * t.J2
def Table.rows (t : Table) : ℕ := roundUp (t.slots * t.width) t.align

/-- **Row values**: z(card, j1, j2, row) is the sum over a and lane of weight(a, lane) x the table's bits.
A claim on a table is a claim on such a z. Those that close a late claim (Protocol/Floats) go last. -/
structure RowValues where
  (table : Table) (z : Secret) (weight : Ix → Ix → Ex) (late := false)
deriving Inhabited
def Table.newRowValues (t : Table) (onPlace onLane : Ix → Ex) : P RowValues :=
  return { table := t, z := ← newSecret [← cards, t.J1, t.J2, t.rows], weight := (onPlace · * onLane ·) }

/-- Places are numbered in blocks of so many. Each card holds an equal run of every block of u. -/
def block : ℕ := 512
/-- A table in its stage. Place (j1, a, j2) has the number first + (j1 J2 + j2) blocks x block + a. -/
structure Placed extends Table where
  first : ℕ
deriving Inhabited
def Table.blocks (t : Table) : ℕ := ceilDiv t.A block
/-- The number of the block b of a chunk. -/
def Placed.blockAt (t : Placed) (j1 j2 b : Ix) : Ix := ↑(t.first / block) + digits [(j1, t.J1), (j2, t.J2), (b, t.blocks)]

/-- What a stage leaves for the column queries and the next stage. -/
structure Folded where
  tables : List Placed
  (sides numbers : ℕ)
  /-- u(card, side, block, i): the fold of the place with the number (block, card, i). -/
  u : Secret
  /-- The fold's weights on rows, on the cards of a side, and on lanes. -/
  (lambda onCard onLane : Arr)
deriving Inhabited
/-- The point at which u's masked weights are wanted: high(side, block) low(place in a block). low has the coefficient. -/
structure PointOfU where
  (high low : Leaf)
deriving Inhabited

/-- A table's queried places. They are those of its copy from first on, on (chunk, group). -/
structure Queried where
  table : Placed
  (first count : ℕ)
  /-- The number of the stage that queried. -/
  stage : ℕ
deriving Inhabited
/-- The queried places of some tables. whole has J2 = 1. A wide copy closes as its pieces: row (j2, r) of whole is row r at j2. -/
structure Copy where
  (whole pieces : Table)
  /-- The prescribed table whose own constraints it has. -/
  source : Option Table
  queried : List Queried
  /-- If the source lies in pages: their labels, and its number among the members. -/
  page : Option (Paged × ℕ) := none
deriving Inhabited
end Readable
