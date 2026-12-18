-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperSite.lean: Super's gadgets, cuts and kinds of weights as rules (functions/super: gadgets.py, rules.py, ranges.py). -/
import KL.SuperBase
import KL.NemRules
import KL.NemOnce
namespace KL.Super
open Spec
open Nemotron (Pieces laid prescribed divide each tok cell weights Bound)
open Nemotron.Axis
/-! The axes are Nemotron's, and these. -/
namespace Axis
@[simps] def quarter : Var := ⟨3, 15⟩
@[simps] def byte (count : ℕ) : Var := ⟨count - 1, 28⟩
@[simps] def edge : Var := ⟨1, 29⟩
@[simps] def strand : Var := ⟨4, 30⟩
@[simps] def narrow : Var := ⟨255, 31⟩
@[simps] def eighth : Var := ⟨7, 33⟩
@[simps] def part : Var := ⟨511, 34⟩
@[simps] def features : Var := ⟨12287, 32⟩
end Axis
open Axis

/-! ## Gadgets, on the planes from f on -/
/-- A quotient by 2^k, of which the remainder is laid. It is shown to be whole. -/
def shifted (t : Cell) (f k : ℕ) (q a : Ex) : Ex := .num (2 ^ k) * q - (a + (.num (2 ^ k / 2) - t.number f k))
def whole (n : Nm) (ixs : List Ix) (bits := 88) : Nm × List Ix × ℤ × ℤ := (n, ixs, -2 ^ bits, 2 ^ bits)
def Curve.rules (C : Curve) (t : Cell) (f : ℕ) (a : Ex) : List Ex := (C.knots.value t f - a) :: C.knots.entry t f
def Curve.out (C : Curve) (t : Cell) (f : ℕ) : Ex := C.knots.pick t f (C.slopes.getD · 0) * t.number (f + C.cut) (C.knots.widest - C.cut) + C.knots.pick t f (C.constants.getD · 0) +
  C.knots.pick t f (C.slopes.getD · 0 / 2 ^ C.closer) * t.number (f + C.cut - C.closer) C.closer
/-- The numbers under n, as a one-hot. -/
def upTo (n : ℕ) : Pieces := ⟨(List.range n).map (↑), List.replicate n 0, 0, n - 1⟩
/-- Fields: the held bits, and an excess with the sign of the top one. -/
def boxRule (t : Cell) (f held excess : ℕ) : Ex := let up := t.plane (f + held - 1)
  (Nemotron.ones t (f + held) excess + .num excess * (up - 1)) * (.num (held - 1 : ℕ) * up - Nemotron.ones t f (held - 1))
def taken (t : Cell) (f held excess : ℕ) : Ex := t.number (f + held) excess - .num (2 ^ excess - 1) * (1 - t.plane (f + held - 1))
def clampRules (t : Cell) (f cut bits far : ℕ) (a : Ex) : List Ex := let low := cut + bits - 1
  [t.number f low + .num (2 ^ low) * (t.number (f + low) 2 - 2 + taken t (f + low) 2 far) - (a + .num (2 ^ cut / 2)), boxRule t (f + low) 2 far]
def clamped (t : Cell) (f cut bits : ℕ) : Ex := t.number (f + cut) (bits - 1) + .num (2 ^ (bits - 1)) * (t.number (f + (cut + bits - 1)) 2 - 2)
/-- Fields: low (12) and the point's size (8). plus is the point or 0, as a field has no divisors of zero. -/
def mirror (t : Cell) (plus a : Ex) : List Ex := [.num (2 ^ 13) * plus - (a + .num (2 ^ 11 + 2 ^ 6) + (.num (2 ^ 12) * t.number 12 8 - t.number 0 12)), plus * (t.number 12 8 - plus)]
def mirrored (t : Cell) (plus : Ex) : Ex := plus * (16 * plus + (t.number 7 5 - 16))
/-- Fields: low, plus (8), minus, and perhaps a plane that says that the point is held. -/
def rectifier (t : Cell) (low fine minus : ℕ) (holds : Bool) (a : Ex) : List Ex := let held : Ex := if holds then t.plane (low + 8 + minus) else 0
  [t.number 0 low + .num (2 ^ low) * (t.number low 8 - t.number (low + 8) minus + .num (2 ^ minus) * held) - (a + .num (2 ^ (low - 1) + 2 ^ (low - fine - 1))),
    (Nemotron.ones t low 8 - 8 * held) * Nemotron.ones t (low + 8) minus] ++ if holds then [held * (8 - Nemotron.ones t low 8)] else []
def rectified (t : Cell) (low fine : ℕ) : Ex := t.number low 8 * (.num (2 ^ (fine - 1)) * (t.number low 8 - 1) + t.number (low - fine) fine)
def padded (t : Cell) (width : ℕ) (zero : List Ex) : Rules := laid t width ((4 - width % 4) % 4) zero
namespace Cut
variable (C : Cut) (t : Cell)
def room : ℕ := C.top + 14 + Nat.clog 2 C.grain
/-- The step under the cap, and its excess. -/
def full : Ex := t.number 0 (C.cap + 1) + t.number (C.cap + 1) C.top
def root (squares : Ex) : Rules := let f := C.cap + 1 + C.top; let g : Ex := .num (C.grain * C.width)
  padded t (f + C.room + C.room) [g * (C.full t * C.full t) - 1 - t.number f C.room - squares,
    t.number f C.room + t.number (f + C.room) C.room + 1 - g * (2 * C.full t - 1), Nemotron.ones t (C.cap + 1) C.top * (.num (C.cap + 1) - Nemotron.ones t 0 (C.cap + 1))]
def factor (root : Cell) : Rules := padded t (C.top + 1 + C.top + C.top) (divide t 0 (C.top + 1) C.top (.num (2 ^ C.top)) (C.full root))
end Cut

/-! ## Boxed rows -/
structure Site where
  (layer : ℕ) (scope : String) (C : Cut) (X : Box) (axis : Var) (K : Code)
namespace Site
variable (S : Site) (B : Batch)
def name (key : String) : Nm := ⟨.cell, S.layer, S.scope ++ key⟩
def wide (key : String) : Cell := ⟨S.name key, tok B [S.axis]⟩
def words (key : String) : Cell := ⟨S.name key, tok B []⟩
def bytes : Var := byte S.K.forms.length
def x : Ex := .leaf (S.name "out") (tok B [S.axis])
def sums : Ex := .leaf (S.name "sums") (tok B [S.axis])
def features : Ex := .leaf (S.name "features") (tok B [S.bytes, S.axis])
def marker : Ex := (S.words B "root").plane S.C.cap
def step : Ex := (S.words B "root").number 0 (S.C.cap + 1)
def rest : Tab := let t := S.wide B "rest"; let f := S.C.shift
  prescribed t (f + S.X.held + S.X.excess) 0 [boxRule t f S.X.held S.X.excess, t.number f S.X.held - (S.wide B "value").number S.X.low S.X.held,
    .num (2 ^ f) * S.x B + (t.number 0 f + .num (2 ^ f * 2 ^ S.X.low) * taken t f S.X.held S.X.excess) - (S.sums B * (S.words B "factor").number 0 (S.C.top + 1) + .num (2 ^ f / 2))]
def feature (i : ℕ) : Ex := .tie (var S.bytes) (num i) * (.num (S.K.form i).1 + (S.wide B "value").form S.K.first (S.K.form i).2)
def value (a : Ex) : Rules := laid (S.wide B "value") (S.X.low + S.X.held) 0 [S.x B - ((S.wide B "value").number 0 (S.X.low + S.X.held) - .num S.X.middle),
  S.sums B - a, S.features B - .upTo S.K.forms.length (S.feature B)]
/-- The cut of the row a. -/
def rules (a ε : Ex) : Rules := .all [(S.rest B).own, S.C.root (S.words B "root") (.sum S.axis (S.sums B * S.sums B) + ε), S.C.factor (S.words B "factor") (S.words B "root"), S.value B a]
def added (key : String) (old : Site) (update : Ex) : Ex := .sums [eighth, part] (.tie (var d) (radix [eighth, part]) * weights S.layer (key ++ "_keep") (each [eighth])) * (old.step B * old.x B) + update
def least (key : String) : Ex := .num (2 ^ S.C.point) * .sum eighth (weights S.layer (key ++ "_least") (each [eighth]))
end Site
def streamAt (layer : ℕ) (scope : String) (C : Cut) : Site := ⟨layer, scope, C, streamBox, d, streamCode⟩

variable (B : Batch) (i : ℕ)
def stored (key : String) (fs : List Var) : Ex := .leaf (cell i key) (tok B fs)
def entry (key : String) (fs : List Var) : Cell := ⟨cell i key, tok B fs⟩
def matrix (key : String) (fs : List Var) : Ex := weights i key (each fs)
/-- A line of weights on a row, and a coded line on its k features. -/
def times (x : Ex) (key : String) (lines : List Ix) (v : Var) : Ex := .sum v (x * weights i key (lines ++ each [v]))
def timesCoded (x : Ex) (key : String) (lines : List Ix) (v : Var) (k : ℕ := 3) : Ex := .sum (byte k) (times i x key (lines ++ each [byte k]) v)

/-! ## Weights -/
/-- Entries within a range, and lines within a bound. All numbers of three bytes are shown by four limbs of six bits. -/
structure Weight where
  core : Nemotron.Weight
  bytes : Bool := false
abbrev Weight.range (r : Weight) : Range := r.core.range
def Weight.spelled (r : Weight) : Rules := let advice : Nm := ⟨.cell, i, r.range.key ++ "/limbs0"⟩
  { zero := [.leaf ⟨.weight, i, r.range.key⟩ (each r.range.axes) - .num r.range.least - .upTo 4 fun k => .num (64 ^ k) * .leaf advice (.num k :: each r.range.axes)]
    within := [(advice, each (limb 4 :: r.range.axes), 0, 63)] }
def Weight.rules (r : Weight) : Rules := .all [if r.bytes then r.spelled i else r.range.rules i, r.core.boundRules i r.core.bound]
def one (key : String) (lines : List Var) (line : List Var := []) (bound : Bound := .none) : Weight := { core := ⟨key, lines, line, -128, 127, 0, bound⟩ }
def two' (key : String) (lines : List Var) (line : List Var := []) (bound : Bound := .none) : Weight := { core := ⟨key, lines, line, -32896, 32639, 0, bound⟩ }
def three (key : String) (lines : List Var) (line : List Var := []) (bound : Bound := .none) : Weight := ⟨⟨key, lines, line, -8421504, 8355711, 4, bound⟩, true⟩
def upTo' (key : String) (axes : List Var) (most : ℤ) (limbs := 0) : Weight := { core := ⟨key, axes, [], -most, most, limbs, .none⟩ }
/-- The words of a block's cut. -/
def cutWords (key : String) (most : ℤ) : List Weight := [upTo' (key ++ "_keep") [eighth] most, { core := ⟨key ++ "_least", [eighth], [], 0, 2 ^ 22, 4, .none⟩ }]
/-- Lines that meet the stream's features. -/
def meets (key : String) (lines : List Var) : Weight := one key lines [byte 3, d] (.length 3680 4)
/-- Slots of more than 32 spans have one more bit of position. -/
def more (B : Batch) : ℕ := if B.spans ≤ 32 then 0 else 1

/-! ## One whole triangle of tiles, also in long slots -/
variable [Fold]
@[simps] def tile (B : Batch) : Var := ⟨cond Fold.on (B.spans * (Fold.half + 1)) (B.spans * (B.spans + 1) / 2) - 1, 19⟩
def firstTile (span : ℕ) : ℕ := span * (span + 1) / 2
def tileRow (tile : ℕ) : ℕ := cond Fold.on (Fold.row tile) <| (List.range 64).countP fun s => firstTile (s + 1) ≤ tile
def tileColumn (tile : ℕ) : ℕ := cond Fold.on (Fold.column tile) (tile - firstTile (tileRow tile))
def tileAt (span k : ℕ) : ℕ := cond Fold.on (Fold.place span k) (firstTile span + k)
def triangle (B : Batch) : Ex := datum "triangle" [tile B, B.span, keyspan B]
def inRow (B : Batch) : Ex := datum "tile_row" [tile B, B.span]
/-- Tiles whose keys belong to another request. -/
def foreign (B : Batch) : Ex := (triangle B * .sum B.listed (B.reads "layout/first" B.span B.listed * datum "below" [B.listed, keyspan B])).sums [B.span, keyspan B]
def later (B : Batch) : Ex := if B.packed then ahead (tile B) + foreign B else ahead (tile B)
def tileData (B : Batch) : Data := [
  (⟨.data, 0, "triangle"⟩, tops [tile B, B.span, keyspan B], fun l => if l.getD 1 0 = tileRow (l.getD 0 0) ∧ l.getD 2 0 = tileColumn (l.getD 0 0) then 1 else 0),
  (⟨.data, 0, "tile_row"⟩, tops [tile B, B.span], fun l => if l.getD 1 0 = tileRow (l.getD 0 0) then 1 else 0),
  (⟨.data, 0, "diagonal"⟩, tops [tile B], fun l => if tileRow (l.getD 0 0) = tileColumn (l.getD 0 0) then 1 else 0),
  (⟨.data, 0, "upper"⟩, tops [pos, key], fun l => if l.getD 0 0 < l.getD 1 0 then 1 else 0)] ++ spares (tile B) ++
  if B.packed then [(⟨.data, 0, "below"⟩, tops [B.listed, keyspan B], fun l => if l.getD 1 0 < l.getD 0 0 then 1 else 0)] else []
end KL.Super
