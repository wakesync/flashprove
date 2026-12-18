-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Nets, the sums under them, and the power constraint (spec/LONG.md, section 4). -/
import Protocol.Chain.Plan
import Protocol.Chain.Third
namespace Readable.Chain
open KL List Model
variable [M : Far]

def trials : ℕ := 10
def items : ℕ := 16
/-- The number of buckets is a prime. A row has one line fewer, and the lines are the places of a page and some more. -/
def buckets : ℕ := if isTotal then 2053 else 1289
def netRows : ℕ := ceilDiv page (buckets - 1)
def lines : ℕ := netRows * (buckets - 1)
/-- wires is 1 at ((trial, line), bucket) if the line falls in the bucket. picks has a bit for each (bucket, trial, item). -/
structure Net where
  (wires picks : Leaf)
/-- Draws a shift for each trial and row, and the items' bits. -/
def drawNet : P Net := do
  work 25
  let shifts ← rawStrings (trials * netRows) (slack * (1 / buckets + 1 / 2 ^ items) ^ trials)
  pure ⟨← made "wires" shifts (.wires shifts.size buckets),
    ← made "picks" (← rawStrings (ceilDiv (buckets * trials * items) 256) 0) (.bits (tops [buckets, trials, items]))⟩

/-- **The sums** over a page's places under the net, of numbers on (unit, k < ks, page, place). A sum is a pair of words, with so
many bits. Row (j1, a) of the table is (unit, k, page) of a lot, and has the items as (j2, i), each in four rows of 32 bits. -/
structure Sums extends Net where
  (table : Table) (ks bits : ℕ)
def newSums (x : Tiling) (ks bits : ℕ) : P Sums := do
  let rows := units * ks * x.pages; let J1 := roundUp (max 1 ((Nat.sqrt (rows / 100) + 1) / 2)) M.cards
  let table := { id := ← fresh, name := "bucket sums", J1, A := ceilDiv rows J1, J2 := trials * items / 32, slots := 1
                 width := 128, hashed := true, aside := true }
  pure { ← drawNet with table, ks, bits }
def Sums.row (S : Sums) (lot : Lot) (unit k page : Ix) : Ix :=
  ↑(units * S.ks * lot.first) + digits [(unit, units), (k, S.ks), (page, lot.pages)]
/-- Batches in, under coins on the items, that the sums are right under these weights. A sum-check over the rows leaves claims
on the table. Returns the weights on places, with which the caller owes the term on the numbers. -/
def Sums.join (S : Sums) (x : Tiling) (onRows : (card unit k page : Ix) → Ex) : Readable.S Leaf := do
  let t := S.table; let coin ← coins; let onItems ← coins (trials * items) (apart := true)
  let onItem (i : Ix) := coin * onItems i
  let w ← define "weights on rows" <| arr card < M.cards, row < t.J1 * t.A; -total (x.lots.map fun lot =>
    sum unit < units, k < S.ks, page < lot.pages; same row (S.row lot unit k page) * onRows card unit k (lot.first + page))
  hint "sums" (S, onItem)
  let [r] := (← move [.dense (arr card < M.cards, j1 < t.J1, a < t.A; w [card, t.A * j1 + a])]).left | throw "sums"
  for (first, count, lanes) in [(0, S.bits / 32, 32), (S.bits / 32, 1, S.bits % 32)] do if lanes > 0 then
    let onQuarter ← constants ((range 4).map fun n => if first ≤ n ∧ n < first + count then 2 ^ (32 * n) else 0)
    let onLane ← constants ((range 32).map fun n => if n < lanes then 2 ^ n else 0)
    let onRow ← define "on rows" <| arr j2 < t.J2, row < 128;
      sum i < 32, quarter < 4; same row (4 * i + quarter) * r.coef * onItem (32 * j2 + i) * onQuarter [quarter]
    claim (← rowValues t (r.eq 2) (onLane [·])) fun z => sum card < M.cards, j1 < t.J1, j2 < t.J2, row < 128;
      r.eq 0 card * r.eq 1 j1 * onRow [j2, row] * z [card, j1, j2, row]
  let onBucket ← define "on buckets" (arr t < trials, b < buckets; sum i < items; onItem (items * t + i) * S.picks [b, t, i])
  let onLine ← feed (← define "on lines" <|
    arr s < lines; sum t < trials, b < buckets; onBucket [t, b] * S.wires [lines * t + s, b])
  define "on places" (arr p < page; onLine [p])

/-! ## The power constraint, in G -/
/-- Weights on (card, unit, page of a lot), as one factor each. -/
abbrev OnPages := List Arr
def OnPages.entry (w : OnPages) (is : List Ix) : Ex := product (w.zipWith (· [·]) is)
def OnPages.total (w : OnPages) : Ex := .overAll (w.map (·.size)) w.entry
def Arr.total (a : Arr) (first := 0) (n := a.size) : Ex := sum i < n; a [first + i]
/-- The term onPage x onRow x onColumn x (the nodes of a level). point has the coins of onColumn. -/
structure OnLevel where
  (onPage : OnPages) (onRow onColumn : Arr) (point : List Coin := [])
/-- The term on these rows, if all their nodes are 1. -/
def OnLevel.ones (x : OnLevel) (first n : ℕ) : P Unit :=
  addKnown (x.onPage.total * Arr.total x.onRow first n * Arr.total x.onColumn)
/-- Names elements on (card, unit, page, place) for the prover, as hint does. -/
structure Valued where name : String
def valued {α : Type} (name : String) (_values : α) : Valued := ⟨name⟩
/-- A node is the product of two in the level below, which has n pairs of rows: a row of ones makes their number even.
One sum-check a level moves a term from the roots to the leaves. -/
def descendTree (rows : ℕ) (leaves : Valued) (onPage : OnPages) (onColumn : Arr) : G OnLevel :=
  (range (log2 rows)).foldrM (init := ⟨onPage, arr _row < 1; 1, onColumn, []⟩) fun level x => do
    let n := ceilDiv rows (2 ^ (level + 1)); x.ones n (x.onRow.size - n); hint "level" (leaves, rows, level)
    let known := (x.onPage ++ [x.onColumn, x.onRow]).mapIdx fun i w => ([i], w.entry)
    let [r] := (← moveG [{ dims := stacked (onPage.map (·.size) ++ [onColumn.size, n]), byCard := true, known
                           unknown := replicate 2 (range 5, 1) }]).left | throw "level"
    let onRow ← define "on rows" <|
      arr row < 2 * n; sum j < n; r.eq 4 j * (same row (2 * j) * r.coef 0 + same row (2 * j + 1) * r.coef 1)
    pure ⟨r.weights.take 3, onRow, r.weights[3]!, r.points[3]!⟩
/-- What the constraint leaves: onBit(k, b) x onPage x eq(point, item) on bit b of the sums, and a term on the values. -/
structure OnBits where
  (sums : Sums) (lot : Lot) (onBit : Leaf) (onPage : OnPages) (point : List Coin)
abbrev OnValues := OnPages × Leaf
/-- The inverses of the bases' powers. The bases' logarithms are drawn, or else 2 ^ (64 k). -/
def Sums.inverses (S : Sums) (bases : Option Leaf) : W Leaf :=
  exp "inverses" (arr k < S.ks, n < S.bits; -(twoPower n * bases.elim (twoPower (64 * k)) (·.halves [k])))
/-- **The power constraint** of a lot: for each item, the values under the net times the inverses of the bases' powers that the
sums' bits name give 1. The leaves of an item's tree are its buckets' products and these inverses, those of a bucket's tree
are its lines' values, and an absent leaf is 1. -/
def Sums.powerRule (S : Sums) (bases : Option Leaf) (values : Valued) (lot : Lot) : G (OnBits × OnValues) := do
  let inverses ← S.inverses bases; let bits := S.ks * S.bits
  let weights ← [M.cards, units, lot.pages, trials * items].mapM (m := P) (coinArray [·] (apart := true))
  addKnown (-OnPages.total weights)
  let x ← descendTree (buckets + bits) (valued "items" (S, values, lot, inverses)) weights.dropLast weights.getLast!
  x.ones 0 buckets; x.ones buckets bits; x.ones (buckets + bits) (x.onRow.size - buckets - bits)
  let onBucket ← define "on buckets" <| arr c < trials * buckets; sum t < trials, b < buckets, i < items;
    same c (buckets * t + b) * x.onColumn [items * t + i] * S.picks.integers [b, t, i] * x.onRow [b]
  addKnown (-(x.onPage.total * Arr.total onBucket))
  let onBit ← define "on bits" <| arr k < S.ks, b < 128;
    sum n < S.bits; same b n * x.onRow [buckets + S.bits * k + n] * (inverses [k, n] - 1)
  let y ← descendTree netRows (valued "lines" (S, values, lot)) x.onPage onBucket
  let byRow ← define "by row" <|
    arr s < lines; sum row < netRows, j < buckets - 1; same s ((buckets - 1) * row + j) * y.onRow [row]
  let onLine ← define "on lines" <| arr s < lines;
    sum t < trials, b < buckets; byRow [s] * y.onColumn [buckets * t + b] * S.wires.integers [lines * t + s, b]
  let onPlace ← define "on places" (arr p < page; onLine [p])
  y.ones 0 y.onRow.size; addKnown (-(y.onPage.total * Arr.total onPlace))
  pure (⟨S, lot, onBit, x.onPage, x.point⟩, y.onPage, onPlace)
def Sums.powerRules (S : Sums) (bases : Option Leaf) (values : Valued) (x : Tiling) : G (List (OnBits × OnValues)) :=
  x.lots.mapM (S.powerRule bases values)
end Readable.Chain
