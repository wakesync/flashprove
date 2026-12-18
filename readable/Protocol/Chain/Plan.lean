-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Long requests in bf16: sizes, tiles and lots of the chain, and what its parts hand on (spec/LONG.md, section 2). -/
import Protocol.Floats.Shape
import Protocol.BinaryClaim
import KL.FarRules
namespace Readable
open List Model

/-- A slot is a chunk of a request. The setting has the rows g of a band, the pushes, and whether this is the total program.
A turn of the head takes a piece of so many rows from each card. -/
@[nospecialize] class Far extends Bfloat where
  (setting : KL.Far.Setting) (piece : ℕ)
/-- Ends a hold that isn't one of a range, the binary end or the signs. -/
def Sheet.letGo (x : Sheet) : B Unit := do
  let others := (← getThe Oracles).bounded.map (·.sheet) ++ (← get).held ++ (← getThe IndexState).signs.toList.map (·.1)
  require (others.countP (·.number = x.number) < (← x.state).held) "not held"; x.release
namespace Chain
variable [M : Far]
abbrev g : ℕ := M.setting.g
abbrev isTotal : Bool := M.setting.total
def parts : ℕ := M.terms.rows / positions
/-- For each slot, card after card: the number parts x request + part of the chunk that it holds. -/
def seated : List ℕ := let B : KL.Far.Seats := ⟨⟨M.cards, M.slots, M.spans, false⟩, parts⟩
  (range (M.cards * M.slots)).map fun i => B.number (i / M.slots) (i % M.slots)
/-- Head i is seat i div cards of card i mod cards. A unit is (seat, layer). -/
def seats : ℕ := M.frame.heads / M.cards
def units : ℕ := seats * layers
def bands : ℕ := volume tokens / g
/-- A page has so many places (tile, key). -/
def page : ℕ := 2 ^ 18
def perPage : ℕ := page / g
/-- The tiles (band, block) within a chunk, and those on earlier chunks of the request. -/
def tileGroups : List (List (ℕ × ℕ)) :=
  let chunk := (seated.flatMap (replicate (positions / g))).toArray; let all := range bands ×ˢ range bands
  [all.filter fun (a, b) => chunk[a]! = chunk[b]! ∧ b ≤ a,
    all.filter fun (a, b) => chunk[a]! / parts = chunk[b]! / parts ∧ chunk[b]! < chunk[a]!]
/-- A range of pages of all units. -/
structure Lot where
  (first pages : ℕ)
deriving Inhabited
/-- All tiles, each group filled up to whole pages, and the lots. -/
structure Tiling where
  (tiles : List (Option (ℕ × ℕ))) (lots : List Lot)
deriving Inhabited
def Tiling.pages (x : Tiling) : ℕ := (x.lots.map (·.pages)).sum
/-- The author picks the pages of a lot in each group. -/
def tiling : P Tiling := do
  let sizes ← choice "lots"; let groups := tileGroups; let counts := groups.map (ceilDiv ·.length perPage)
  require (sizes.length = 2 ∧ 0 ∉ sizes ++ counts) "lots"
  let pages := (counts.zip sizes).flatMap fun (n, most) => (range (ceilDiv n most)).map fun i => min most (n - most * i)
  pure ⟨(groups.zip counts).flatMap fun (x, n) => (x.map some).rightpad (n * perPage) none,
    (pages.scanl (· + ·) 0).zipWith .mk pages⟩
/-- The high parts of the curves. Each piece has the low parts KL.Far.curve. -/
def curves : List (List ℕ) := (168 :: if isTotal then [8] else []).map fun n => (range n).map fun j => 2 ^ (n - 1 - j)

/-- A layer's pairs. The held tables fix their labels. picked is 1 at a head's source, live if it has one, and far if the
layer sees earlier chunks. number stands for the implicit sums in what tensors read. The bounds are constraints. -/
structure Region where
  (number : ℕ) (q k rows : Grid) (picked live far : Tensor) (bounds : List Tensor)
  /-- On (tokens, heads): the values of the head's source under the weights that the layer's stage left on the features. -/
  keys : Tensor := 0
deriving Inhabited
/-- What steps 1 and 2 leave: the limbs on (m, j, k), and the fold U of u, on places, under the advised weights onRows.
U's sheet is held until its rider has gone. -/
structure OnCells where
  (limbs : Leaf) (U : Secret) (onRows : (card unit k page : Ix) → Ex) (sheet : Sheet)
/-- The term on e that step 6 leaves, and the exponents t on (m, push, t or t', half). -/
structure OnEnds where
  (onUnit : (card unit : Ix) → Ex) (onHalf onPage onPlace : Ix → Ex) (t : Leaf)
end Chain
end Readable
