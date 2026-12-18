-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where words lie under a binary root (spec/MACHINE.md, section 11). All parts are aligned, so eq splits into factors.
Only layout: RootLayout.fits tests that stream and islands are aligned, lie behind the randomness and don't overlap. -/
import Protocol.Floats.Coded
namespace Readable
open KL List

deriving instance DecidableEq for Form
/-- What a binary root knows of a table. -/
structure Hashed where
  (id J1 A J2 rows slots width planeRows : ℕ) (coded : List Form)
deriving DecidableEq
def Table.asHashed (t : Table) : Hashed := { t with rows := t.words.rows, planeRows := t.rows }
/-- A *long place* (j1, a) of a table has J2 x rows / 2 words, a word being a pair of rows. A block holds, for all j1, some
slices of 2 ^ width words from word first on, of many runs of 2 ^ size places from place a on. It lies at this address,
on (j1, slice, run, place, word). -/
structure WordBlock where
  table : Hashed
  (first slices width a many size : ℕ)
  address : ℕ := 0
def WordBlock.words (b : WordBlock) : ℕ := b.table.J1 * b.slices * b.many * 2 ^ (b.size + b.width)
/-- Slices have 64 words, but the end may have some narrower ones, each counted as three words more.
Runs have 2 ^ 12 places, and the rest goes by the bits of A. -/
def Hashed.blocksOfWords (t : Hashed) (narrow : ℕ) : List WordBlock :=
  let words := t.J2 * t.rows / 2; let rest := words % 64
  let ways := (range' 1 6).reverse.sublists.filter fun l => l.length ≤ narrow && rest ≤ (l.map (2 ^ ·)).sum
  let widths : List ℕ := (ways.argmin fun l => 8 * (l.map (2 ^ · + 3)).sum + l.length).get!
  let cuts : List (ℕ × ℕ × ℕ) := if widths == [6] then [(0, ceilDiv words 64, 6)]
    else (0, words / 64, 6) :: widths.zipWith (fun u first => (first, 1, u)) ((widths.map (2 ^ ·)).scanl (· + ·) (words - rest))
  let runs := (range 12).map (fun i => (t.A / 2 ^ (i + 1) * 2 ^ (i + 1), t.A / 2 ^ i % 2, i)) ++ [(0, t.A / 2 ^ 12, 12)]
  filter (·.words > 0) <| cuts.flatMap fun (first, slices, width) => runs.map fun (a, many, size) =>
    { table := t, first, slices, width, a, many, size }
/-- The *stream*: all blocks end to end, by falling size. -/
def wordStream (tables : List Hashed) (narrow : ℕ) : List WordBlock :=
  let blocks := (tables.flatMap (·.blocksOfWords narrow)).sortBy fun b c => b.size + b.width ≥ c.size + c.width
  blocks.zipWith (fun b address => { b with address }) ((blocks.map (·.words)).scanl (· + ·) 0)

/-- A card's message, in columns of 64 words: randomness, *islands* for earlier roots' folded rows, and in between the stream. -/
structure RootLayout where
  blocks : List WordBlock
  /-- For each folded row, the first columns of its elements' low words and of their high words. -/
  islands : List (ℕ × ℕ)
  /-- The stream's parts: the first column and how many. -/
  parts : List (ℕ × ℕ)
  length : ℕ
deriving Inhabited
/-- Each half of a folded row takes the first free room at a multiple of a power of two from its length; long rows go first. -/
def layOut (randomness narrow : ℕ) (tables : List Hashed) (folded : List ℕ) : RootLayout := Id.run do
  let blocks := wordStream tables narrow
  let grain := (blocks.map fun b => 2 ^ (b.size + b.width) / 64).foldl max 64
  let start := roundUp randomness grain
  let mut taken := [(0, start)]; let mut islands := replicate folded.length (0, 0)
  for (n, k) in folded.zipIdx.sortBy (·.1 ≥ ·.1) do
    let step := max (2 ^ log2 n / 64) grain; let room := roundUp (n / 64) grain
    for _half in range 2 do
      let candidates := (taken.map (roundUp ·.2 step)).sortBy
      let x := (candidates.find? fun x => taken.all fun (first, stop) => x ≥ stop ∨ x + room ≤ first).getD 0
      taken := taken ++ [(x, x + room)]; islands := islands.modify k fun q => (q.2, x)
  let rooms := taken.sortBy (·.1 ≤ ·.1)
  let columns := roundUp (blocks.map (·.words)).sum 4096 / 64
  let stop := rooms.tail.foldl (fun stop room => if stop > room.1 then stop + (room.2 - room.1) else stop) (start + columns)
  let length := max stop rooms.getLast!.2
  let parts := rooms.zipWith (fun room next => (room.2, next - room.2)) (rooms.tail.map (·.1) ++ [length])
  pure ⟨blocks, islands, parts.filter (·.2 > 0), length⟩
/-- The first address in the stream of each part, and the stream's length; a *unit* divides all parts. -/
def RootLayout.firsts (x : RootLayout) : List ℕ := (x.parts.map (64 * ·.2)).scanl (· + ·) 0
def RootLayout.unit (x : RootLayout) : ℕ := (x.firsts.dropLast ++ x.parts.map (64 * Prod.fst ·)).foldl Nat.gcd (2 ^ 18)
end Readable
