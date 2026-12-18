-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover on stacks: operands of both sum-checks, rows' values, folds, shares and the copy's pads. -/
import Prover.Mind
import Direct.TilesMeaning
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting]
local notation "c" => Setting.parameters.cards
namespace Stacked
variable (z : Stack.V) (v : Values)
/-- Fold f of numbers by row. -/
def fold (blocks : List Block.V) (f : ℕ) (x : ℕ → F) : F :=
  (blocks.map fun b => ∑ j ∈ range b.count, b.coins (b.count * f + j) * x (b.first + j)).sum
def places : ℕ := z.oracle.code.length / (c * z.limbs * z.width)
/-- Of the rows v: entry i of limb l in a card's run of a row. -/
def entry (card l i row : ℕ) : F :=
  let n := z.oracle.code.length / c; v [z.oracle.code.randomness + n * card + n / z.limbs * l + i, row]
/-- The row that has row r of a kept oracle's runs. -/
def rowOf (first rows r : ℕ) : ℕ := first + c * (r % rows) + r / rows
/-- Entry e of a part. -/
def read (place : ℕ × ℕ × ℕ × List (ℕ × ℕ)) (part card l e : ℕ) : F :=
  let columns := place.2.2.2[part]!.2
  entry z v card l (e % columns) (rowOf place.2.1 place.2.2.1 (((place.2.2.2.take part).map (·.1)).sum + e / columns))
/-- A place's limbs and words under their weights. -/
def place (onLimb onWord : ℕ → F) (card j row : ℕ) : F :=
  ∑ l ∈ range z.limbs, ∑ e ∈ range z.width, onLimb l * onWord e * entry z v card l (z.width * j + e) row
/-- The rows behind their randomness. -/
def behind : Values := fun l => v ((z.oracle.code.randomness + l.headD 0) :: l.tail)
/-- Over columns, on (card, entry, limb): a claim's lines under their weights, and the fold under its own. -/
def lines (x : RowClaim.V) : Values := fun l => ∑ line ∈ range x.a.shape[1]!,
  x.a [l[0]!, line] * read z v x.place x.tensor.part l[0]! l[2]! (x.tensor.first + Arr.size.V x.b * line + l[1]!)
def columns (claims : List (List RowClaim.V × List TileClaim.V)) : List Values :=
  (z.onFold.toList.map fun onFold l => ∑ f ∈ range 2, ∑ j ∈ range (places z),
    onFold f * z.onRun l[0]! j * fold z.blocks f (entry z v l[0]! l[2]! (z.width * j + l[1]!))) ++
  claims.flatMap fun q => q.1.map (lines z v) ++ q.2.map (·.operand (behind z v))
/-- Each closing oracle takes its claims, or else one with the weights 0. -/
def taken : List Kept.V → List RowClaim.V → List TileClaim.V → List (List RowClaim.V × List TileClaim.V)
  | [], _, _ => []
  | k :: ks, all, tiled => let place := (k.stack, k.first, k.rows, k.parts); let t := k.tensors[0]!; let q := all.partition (·.place = place)
    let p := tiled.partition (·.place = (k.stack, k.first, k.rows, k.tiling.getD []))
    if k.tiling.isSome then ([], p.1.reverse) :: taken ks all p.2 else
    (if q.1.isEmpty then [⟨place, t, ⟨[c, t.rows], 0⟩, ⟨[t.pitch], 0⟩, 0⟩] else q.1.reverse, []) :: taken ks q.2 tiled
variable (parts : List (Kept.V × List (ℕ × Summand.V))) (onLimb onWord : ℕ → F)
def onRuns (k : Kept.V) (card row j : ℕ) : F := place z v onLimb onWord card j (rowOf k.first k.rows row)
/-- Over the places of tensors in tiles. -/
def tiles : List Values := parts.flatMap fun (k, x) => x.map fun q => q.2.byNumber fun card =>
  Tiles.read (k.stack, k.first, k.rows, k.tiling.getD []) (onRuns z v onLimb onWord k card) q.1
/-- Over places, on (card, fold or row, place). -/
def runs : List Values := (z.onFold.toList.map fun _ l => fold z.blocks l[1]! (place z v onLimb onWord l[0]! l[2]!)) ++
  parts.flatMap fun (k, x) => x.map fun q => q.2.byPlace fun card row => onRuns z v onLimb onWord k card (q.1 + row)
/-- A card's part of a row's value. -/
def onCard (card row : ℕ) : F := ∑ j ∈ range (places z), z.onRun card j * place z v z.onLimb z.onWord card j row
end Stacked
namespace Mind
open Stacked
variable (z : Stack.V) (m : Mind)
def overColumns (closing : List Kept.V) (all : List RowClaim.V) (tiled : List TileClaim.V) : Mind :=
  m.operands fun n _ h => (columns z (m.rows z.oracle.word.id h) (taken closing all tiled))[n]!
def overTiles (parts : List (Kept.V × List (ℕ × Summand.V))) (onLimb onWord : ArrV) : Mind := m.operands fun n _ h => (tiles z (m.rows z.oracle.word.id h) parts (onLimb [·]) (onWord [·]))[n]!
def overPlaces (parts : List (Kept.V × List (ℕ × Summand.V))) (onLimb onWord : ArrV) : Mind :=
  m.push fun n _ h => (Stacked.runs z (m.rows z.oracle.word.id h) parts (onLimb [·]) (onWord [·]))[n]!
/-- Under the weights that the last sum-check left. -/
def keptValues (k : Kept.V) (x : SecretV) (y : Reduced.V) (onLimb onWord : ArrV) : Mind := m.fill x fun h l => ∑ card ∈ range c,
  onCard { z with onRun card j := Reduced.eq.V y 0 card * eqAtV (y.points.drop 2).reverse.flatten j, onLimb := (onLimb [·]), onWord := (onWord [·]) }
    (m.rows z.oracle.word.id h) card (k.first + c * l[1]! + l[0]!)
def shares (x : SecretV) : Mind := m.fill x fun h l => fold z.blocks l[1]! (onCard z (m.rows z.oracle.word.id h) l[0]!)
/-- The cards' runs of n columns from first on, of both folds. -/
def folds (o : Oracle.V) (blocks : List Block.V) (first n : ℕ) (x : SecretV) : Mind :=
  m.fill x fun h l => fold blocks l[1]! (m.rows o.word.id h [first + n * l[0]! + l[2]!, ·])
def pads (o : Oracle.V) : Mind := m.operands fun _ _ h l => m.rows KL.copy h [o.code.padStart + l[2]!, c * l[1]! + l[0]!]
/-- The index's rows are public. -/
def index (rows : Values) : Mind := m.set "rows" indexWord fun _ => rows

at_hint "columns" b : Stack × List Kept × List RowClaim × List TileClaim => (overColumns b.1 · b.2.1 b.2.2.1 b.2.2.2)
at_hint "tiles" b : Stack × List (Kept × List (ℕ × Summand)) × Arr × Arr => (overTiles b.1 · b.2.1 b.2.2.1 b.2.2.2)
at_hint "places" b : Stack × List (Kept × List (ℕ × Summand)) × Arr × Arr => (overPlaces b.1 · b.2.1 b.2.2.1 b.2.2.2)
at_hint "kept values" b : Stack × Kept × Secret × Reduced × Arr × Arr => (keptValues b.1 · b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2)
at_hint "shares" b : Stack × Secret => (shares b.1 · b.2)
at_hint "fold runs" b : Oracle × List Block × ℕ × ℕ × Secret => (folds · b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2)
at_hint "pads" b : Oracle => (pads · b)
end Mind
end Readable.Direct
