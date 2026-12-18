-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of a stage. -/
import Direct.RegionTerms
import Direct.Twins.IndexTypes
import Direct.Twins.Binary
import Direct.StageRowsLeft
import Direct.StageMatrix
import Direct.QueryTerm
import Prover.Signs
import Protocol.Stage
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
twin_structure Stage AfterRootC
twin Stage.region
variable [Setting]
local notation "c" => Setting.parameters.cards
def layoutOf (tables : List Placed.V) (sides numbers rows : ℕ) : Layout :=
  ⟨sides, log2 (c / sides), numbers, rows, tables.map (·.slab)⟩
def _root_.Readable.Stage.V.layout (x : Stage.V) : Layout := layoutOf x.tables x.sides x.numbers x.rows
/-- The places of each Gram matrix of a table. -/
def _root_.Readable.Stage.V.groups (x : Stage.V) (t : Placed.V) : List (List Slab) := (Stage.region.V x t.toTable).elim [[t.slab]] (·.groups t.slab)
namespace Mind
def tabs (m : Mind) (h : Hid) : Tabs F := (m.get "table" · h)
/-- All syndromes of a row. -/
def syndromeSums (m : Mind) (L : Layout) (A : Matrix) (h : Hid) (card row lane : ℕ) : Sums F :=
  (A.checks Setting.string c (signs h) L.sides).of L (L.laid (m.tabs h) card row lane) 1
def committed (m : Mind) (L : Layout) (A : Matrix) (h : Hid) : Wide F := fun card row lane side q =>
  if q < A.count A.committed L.sides then m.syndromeSums L A h card row lane (A.committedAt A.committed L.sides side q) else 0
/-- The committed ones as a table of bits, and as plain words. -/
def syndromes (L : Layout) (A : Matrix) (Y : Table.V) (m : Mind) : Mind := let y := m.committed L A
  (m.set "table" Y.id fun h => clip (Y.slab.shape c) fun l =>
    if (y h (l[0]! % L.half) (l[3]! / A.width) l[4]! (l[0]! / L.half) l[2]!).val.testBit (l[3]! % A.width) then 1 else 0).operands
    fun _ _ h l => y h l[0]! (l[2]! / 32) (l[2]! % 32) 0 l[1]!
variable (x : Stage.V)
def laid (m : Mind) (h : Hid) : Wide F := x.layout.laid (m.tabs h)
def chainSums (m : Mind) : Mind := let L := x.layout
  (m.set "stage" 0 fun h l => L.stacked (m.laid x h) L.tables 0 l[0]! l[1]! l[2]! l[3]! l[4]!).say fun h l =>
    (x.chain.sifting c).Z L (m.laid x h) (192 / c * l[0]! + l[1]!) l[2]!
variable (read : AfterRootC.V) (zs : List (List RowValues.V)) (qs : List Lodger)
def chained : ℕ → ℕ → F := (x.chain.sifting c).v read.onSums
/-- All G, all T, each table's row values, and the regions' products. -/
def grams (m : Mind) : Mind := let L := x.layout; m.operands fun n i h => twoOperands (m.laid x) (chained x read) L x.tables
  (x.tables.flatMap x.groups) read.chained zs (fun h n => qs[n]?.elim 0 (·.operand L (m.laid x h))) h n i
variable (two : TwoRows.V) (one : OneRow.V)
def terms : List (Layout.Left F) := (partedAll (chained x read) two x.tables zs).map (·.toLeft) ++
  onGrams two (x.tables.flatMap x.groups) 0 ++ (qs.zip (two.onValues.drop x.tables.length)).flatMap fun q => q.1.parts q.2
def forms (m : Mind) : Mind := let L := x.layout; let all := terms x read zs qs two
  ((m.set "stage" 1 fun h l => (x.A.heldAt x.A.committed l[3]!).elim 0 (m.syndromeSums L x.A h l[0]! l[1]! l[2]!)).setForm 2
    fun h v => L.Q all (m.laid x h) v v).setForm 3 fun h => L.l all (m.laid x h)
def oneRow (m : Mind) : Mind := m.setForm 4 fun h => x.layout.atLanes (terms x read zs qs two) (m.laid x h) one.ofQ one.ofL (one.lambda [·])
def folded (u : SecretV) (lambda : LeafV) (r : Reduced.V) (m : Mind) : Mind := m.fill u fun h l =>
  x.layout.fold (lambda [·]) (r.weights[2]! [·]) (fun i => Reduced.eq.V r 0 (i / 8) * Reduced.eq.V r 1 (i % 8)) (m.laid x h)
    l[1]! (512 * l[2]! + (512 / c * l[0]! + l[3]!))
/-- The masked weights on u: the chain's and the matrix's, and later the copies'. -/
def onU (r : Reduced.V) (f : Folded.V) (y : Owed.V) (m : Mind) : Mind := m.set "stage" 5 fun h l =>
  x.layout.chainWeights (Reduced.coef.V r 0) one.ofL (f.onCard [·]) (f.onLane [·]) (chained x read)
    (partedAll (chained x read) two x.tables zs) l[0]! l[1]! + y.A.dot y.W (y.A.signed Setting.string c (signs h) l[0]! l[1]!)
def veiled (all : Array Queries.V) (pages : List OnPages.V) (m : Mind) : Mind := let q := all[all.size - 1]!; let L := q.layout
  let w n h := if 1 < n then 0 else L.onSheet (if n = 0 then (m.get "stage" 5 h [·, ·]) + L.onSpots q.g q.digit q.weights + (pages.map (·.linear L q.toFolded)).sum
    else (pages.map (·.squares)).sum)
  { m with get := Function.update m.get "masked weights" w }
def plainCopy (t : Table.V) (m : Mind) : Mind := m.operands fun _ _ h l =>
  t.slab.entry (m.tabs h) l[0]! (l[1]! / t.A) (l[1]! % t.A) 0 (l[2]! / 32) (l[2]! % 32)
def wordBits (w : Words) (m : Mind) : Mind := m.operands fun _ _ h l => m.secret w.key h [l[0]!, w.run * l[1]! + l[2]!, l[3]!]
abbrev Rowed := Stage × AfterRootC × List (List RowValues) × List (((Placed × ℕ) × Region) × List MemberClaim)
instance : Sem Unseen (Tabs F → Values) := ⟨fun _ _ _ => True, fun _ _ => trivial⟩
@[den] theorem den_unseen {ω} : den ω Unseen.mk 0 := trivial
at_hint "more" b : Unseen => fun m => m.say (b <| m.tabs ·)
at_hint "syndromes" b : (List Placed × ℕ × ℕ × ℕ) × Matrix × Readable.Table => syndromes (layoutOf b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2) b.2.1 b.2.2
at_hint "chain sums" b : Stage => chainSums b
at_hint "grams" b : Rowed => grams b.1 b.2.1 b.2.2.1 b.2.2.2
at_hint "two rows" b : Rowed × TwoRows => forms b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2 b.2
at_hint "one row" b : Rowed × TwoRows × OneRow => oneRow b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2 b.2.1 b.2.2
at_hint "u" b : Stage × Secret × Leaf × Reduced => folded b.1 b.2.1 b.2.2.1 b.2.2.2
at_hint "weights on u" b : Rowed × TwoRows × OneRow × Reduced × Readable.Folded × Readable.Owed =>
  onU b.1.1 b.1.2.1 b.1.2.2.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2
at_hint "masked weights" b : Array Queries × List OnPages => veiled b.1 b.2
at_hint "plain copy" b : Readable.Table => plainCopy b
at_hint "bits of words" b : Words => wordBits b
end Mind
end Readable.Direct
