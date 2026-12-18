-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Entry.lean: the planes of one entry, its rules and forms (functions/exact/gadgets.py), and a site's rules (sites.py). -/
import KL.SpecExact
import KL.MixCurves
namespace KL.Bf16
open Spec Lin

def never (f g : Lin) : Never := [(f, g)]
def bitRule (f : Lin) : Never := [(f, f - 1)]
def hot (first n : ℕ) : Never := bitRule (weighed first n 1)
def total (l : List Lin) : Lin := l.foldr (· + ·) 0
/-- 1 in these states. -/
def among (first n : ℕ) (p : ℕ → Bool) : Lin := pick first n fun j => if p j then 1 else 0
def state (first n : ℕ) : Lin := pick first n (·)
/-- The bits of a one-hot's state. -/
def spelled (first n : ℕ) : List Lin := (List.range n.size).map fun i => among first n (·.testBit i)
def planes (first n : ℕ) : List Lin := (List.range n).map fun i => plane (first + i)
/-- The flag says whether the states of two one-hots add up to less than the bound. The first has the number a and these rows. -/
def under (a : Lin) (rows : List Lin) (first n bound : ℕ) (flag : Lin) : Never :=
  (flag, (2 : ℤ) * (a + state first n - ⟨bound, []⟩) + 1) :: (rows.take bound).mapIdx fun i x => (x, pick first n fun j => max (2 * (bound - i - j : ℤ) - 1) 0)

/-- What a kind of cell reads from its planes. E1 counts 2 ^ -point, and a cell is 2 ^ -unit 16 ^ level wide. -/
structure Reading where
  (width unit point valuePoint edgeUnit lineUnit room : ℕ := 0)
  rules : List Never := []
  (side outer level E1 E2 edge line size highest masked F2 : Lin := 0)
  rate : Lin := 1
  hashed : List Lin := []

namespace Store
def sign := plane 0
def one : Lin := 1 - (2 : ℤ) * sign
def signed (k : ℕ) : Lin := plane k - sign
def kept (i : ℕ) : Lin := if i = 0 then 0 else signed (1 + i)
def half (f : ℕ) : Lin := signed (13 + f)
def rest (f : ℕ) : Lin := signed (17 + f)
def ended (i : ℕ) : Lin := plane (23 + i) - plane (24 + i)
def longer (f : ℕ) : Lin := [one - ended 5, signed 20, signed 21, kept 11].getD f 0
def bit (f : Lin) : Never := never f (f - one)
def spell (first n : ℕ) : Lin := number first n - (2 ^ n - 1 : ℤ) * sign
def level : Lin := (8 : ℤ) * state 30 7 + state 37 7
def whole : Lin := (2 : ℤ) * spell 2 11 + (1020 : ℤ) * ended 5
def reading : Reading where
  width := 44; unit := 134; point := 134; valuePoint := 133; room := 2
  rules := [hot 24 6, hot 30 7, hot 37 7, never (plane 24 + plane 26 + plane 28) sign, never (plane 25 + plane 27 + plane 29) (1 - sign), never (plane 24 + plane 25) level,
    bitRule (plane 36 + plane 43 - (2 : ℤ) * (plane 26 + plane 27 + plane 28 + plane 29)), bit ((2 : ℤ) * longer 2 - longer 3 - kept 10), bit ((2 : ℤ) * longer 1 - longer 2 - kept 9),
    bit ((2 : ℤ) * (one - ended 1 - ended 5) - longer 1 - kept 8), never (ended 3) (longer 2)] ++ [0, 1, 2, 3].map (fun f => never (half f) (one - longer f + longer (f + 1))) ++
    [1, 2, 3].flatMap (fun f => [never (rest (f - 1)) (one - longer f), never (kept f) (longer f)]) ++
    [bit ((8 : ℤ) * one - total ([2, 3, 4, 5, 6, 7, 8].map kept) - longer 1 - ended 1 - ended 3 - ended 5 - (2 : ℤ) * spell 22 2),
      never (ended 5) (total ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map kept) + plane 1 - sign)]
  side := plane 1; outer := plane 28 + plane 29; level := level
  E1 := pick 30 7 fun j => 2 ^ (32 * j)
  E2 := pick 37 7 (16 ^ ·)
  edge := whole + spell 13 4 + spell 17 3 - sign + plane 1
  size := whole + (2 : ℤ) * spell 13 4
  hashed := plane 1 :: ((List.range 12).map fun i => sign + kept i + (if i < 4 then half i else 0) + if i < 3 then rest i else 0) ++ sign :: spelled 37 7 ++ spelled 30 7
end Store

namespace Decay
def wired (i : ℤ) : Lin := if i = 0 then 1 else if 0 ≤ i then plane i.toNat else 1 - plane (-1 - i).toNat
def reading : Reading where
  width := 46; unit := 8; point := 155; valuePoint := 155; lineUnit := 8
  rules := [hot 19 20, hot 39 7, never (among 19 20 (18 ≤ ·)) (number 1 8 + number 39 7), never (plane 36 + plane 37) (plane 0), never (plane 38) (1 - plane 0)] ++
    gates.mapIdx fun i g => bitRule (total (g.map wired) - (2 : ℤ) * plane (9 + i))
  side := plane 0; outer := among 19 20 (18 ≤ ·)
  E1 := pick 19 20 fun j => if j < 18 then 2 ^ (136 - 8 * j) else 0
  E2 := pick 39 7 fun j => 2 ^ (7 - j)
  size := total (wireWeights.mapIdx fun i x => x * wired i)
  line := (2048 : ℤ) * pick 19 20 (fun j => if j < 19 then j else 0) + (256 : ℤ) * state 39 7 + number 1 8 + plane 0 - plane 38
  highest := among 19 20 (· = 0); masked := among 19 20 (19 ≤ ·)
  hashed := planes 0 46
end Decay

namespace Gate
def piece (j : ℕ) : Piece := pieces.getD (j - 10) default
def step (j : ℕ) : ℕ × ℕ := steps.getD (j - 8) default
def is (p : ℕ → Bool) : Lin := among 28 49 p
def some (p : Piece → Bool) : Lin := is fun j => 10 ≤ j ∧ p (piece j)
def beside (p : Piece) : Bool := p.start = -2 ∨ p.start = 0
def levels (j : ℕ) : ℤ := if j < 4 then 8 * j else if j < 8 then 8 * j + 3 else if j < 10 then 63 else if beside (piece j) then 32 else 34
def starts (j : ℕ) : ℤ := if j < 9 then 0 else if j = 9 then -25346 else (piece j).first
def roots (j : ℕ) : ℤ := if j < 4 then 512 else if j < 9 then 1024 else if j = 9 then 0 else (piece j).root
def scales (j : ℕ) : ℤ := if j < 4 then 2 ^ (32 * j + 25) else if j < 8 then 2 ^ (32 * j + 37) else if j = 8 then 2 ^ 289 else if j = 9 then 0 else (piece j).slope * 2 ^ (157 - (piece j).halvings)
def level : Lin := pick 28 49 levels + pick 77 21 fun j => if j < 8 then j else 0
def unequal : Lin := plane 14 + weighed 10 4 1 - is (· < 8) + plane 15 - (5 : ℤ) * plane 16
def low : Lin := number 2 12 + (4096 : ℤ) * (is (· = 8) - plane 14)
def high : Lin := pick 28 49 starts + pick 77 21 (fun j => if j < 8 then 0 else 64 * (step j).1) + number 18 10
def reading : Reading where
  width := 98; unit := 144; point := 180; valuePoint := 180; edgeUnit := 11; lineUnit := 8; room := 6
  rules := [hot 28 49, hot 77 21, never (among 77 21 (· = 0)) (is (10 ≤ ·)), never (among 77 21 fun j => 0 < j ∧ j < 8) (1 - is (· < 8))] ++
    (List.range 14).map (fun i => never (among 77 21 (· = 8 + i)) (1 - some (·.has (step (8 + i)).1))) ++
    [never (plane 14) (1 - is (· < 4)), never (plane 15) level, never (plane 16) (1 - plane 15), never (number 10 4) (1 - is (· < 8)), bitRule (unequal - (2 : ℤ) * plane 17),
      never (plane 15) unequal, never (plane 1) (is (· < 8) + some beside + is (· = 8)), never (1 - plane 1) (is (· = 9)), never (plane 0 + number 2 8) (1 - is (· < 8) - some beside)] ++
    (List.range 10).map fun j => never (plane (18 + j)) (1 - some (2 ^ j < 64 * ·.width))
  side := plane 0 + plane 1; outer := is (· = 8) + is (· = 9); level := level
  E1 := pick 28 49 scales
  E2 := pick 77 21 fun j => if j < 8 then 16 ^ j else (step j).2
  edge := low + plane 0
  line := high + plane 1 + is fun j => 4 ≤ j ∧ j < 9
  rate := pick 28 49 roots + number 18 9
  size := (512 : ℤ) * high + (2 : ℤ) * low + (256 : ℤ) * (is (10 ≤ ·) - some beside) + is (· < 8) + some beside - plane 15 + (2 : ℤ) * plane 16
  hashed := (plane 0 + plane 1) :: (planes 2 13 ++ [0, 0]).zipWith (· + ·) (planes 25 3 ++ List.replicate 5 0 ++ planes 18 7) ++ spelled 77 21 ++ spelled 28 49
end Gate

namespace Square
def tops : Lin := weighed 8 4 1
/-- Planes 13 to 15 say small, dead and huge. -/
def reading : Reading where
  width := 22; unit := 20; point := 20; valuePoint := 42; room := 1
  rules := [hot 13 3, hot 16 6, never (plane 13 + plane 14) (1 - among 16 6 (· = 0)), never (plane 15) (1 - among 16 6 (· = 6) + plane 0), never (plane 14) (1 - plane 0), never (plane 14 + plane 15) (number 1 11),
    never (plane 13) tops, bitRule (tops - 1 + plane 13 + plane 14 + plane 15 - (2 : ℤ) * plane 12)]
  side := plane 0; outer := plane 14 + plane 15; level := state 16 6
  E1 := 1
  E2 := pick 16 6 (16 ^ ·)
  F2 := pick 16 6 (256 ^ ·)
  edge := number 1 11 + plane 0 + (2048 : ℤ) * plane 15 - plane 14
  size := (2 : ℤ) * number 1 11 + 1 + (4094 : ℤ) * plane 15 - plane 13 - plane 14
  hashed := planes 0 12 ++ plane 14 :: spelled 16 6
def rows : List Lin := (among 16 6 (· = 0) - plane 14) :: planes 16 5 ++ [plane 21 - plane 15]
def counted : Lin := state 16 6 + (8 : ℤ) * plane 14 + (2 : ℤ) * plane 15
end Square

namespace Logistic
def most : ℕ := 199
def knot (j : ℕ) : Knot := knots.getD j default
def of (f : Knot → ℤ) : Lin := pick 15 most fun j => f (knot j)
def reading : Reading where
  width := 15 + most; unit := 13; point := 175; valuePoint := 175; lineUnit := 13
  rules := [hot 15 most, never (among 15 most (· = 0)) (1 - plane 0), never (among 15 most (· = most)) (plane 0)] ++ (List.range 14).map fun j => never (plane (1 + j)) (of fun k => if k.width ≤ 2 ^ j then 1 else 0)
  side := plane 0; outer := among 15 most fun j => j = 0 ∨ j = most
  E1 := of fun k => 2 ^ (175 - k.halvings)
  E2 := of (·.e)
  line := of (·.start) + number 1 14 + plane 0
  size := of (·.a) + (2 : ℤ) * number 1 14
  rate := of (·.b) + (2 : ℤ) * number 1 14
  hashed := planes 0 15 ++ spelled 15 most
end Logistic

namespace Count
def floor : Lin := number 2 13 + pick 15 3 fun j => if j < 2 then 8192 * j else 8192 * (j - 4)
def reading : Reading where
  width := 18; unit := 1; lineUnit := 1
  rules := [hot 15 3]
  side := plane 0
  line := (2 : ℤ) * floor + plane 1 + plane 0
  size := floor + plane 1
  highest := plane 15 + plane 16
  hashed := planes 0 18
end Count
/-- A store from level 26 on. -/
def Floor.reading : Reading := let R := Store.reading; let few := among 30 7 (· < 3)
  { R with rules := R.rules.take 3 ++ [[(plane 32, among 37 7 (· < 2)), (few, few)], never (plane 24 + plane 25) (Store.level - 26)] ++ (R.rules.drop 3).eraseIdx 2 }

inductive Shape | sign | fraction | store | decay | gate | square | logistic | either | whole | floor
deriving DecidableEq
/-- A fraction's first two planes are called short. -/
def Shape.reading : Shape → Reading
  | .sign => { outer := 1 } | .fraction => { width := 3, side := plane 2, line := plane 2, hashed := [plane 2] }
  | .store => Store.reading | .decay => Decay.reading | .gate => Gate.reading
  | .square => Square.reading | .logistic => Logistic.reading | .either => { width := 1, side := plane 0, outer := 1, hashed := [plane 0] } | .whole => Count.reading | .floor => Floor.reading
/-- A cell, and the distance of the sum from its boundary. Sums count 2 ^ -point. -/
structure Entry where
  shape : Shape
  (point high last : ℕ)
  lastOfSecond : ℕ := 0
namespace Entry
variable (E : Entry)
abbrev cell : Reading := E.shape.reading
def first : ℤ := 10 + E.cell.unit - 4 * E.high
/-- The first planes of the fields d, k2, room and k1. -/
def d : ℕ := E.cell.width
def k2 : ℕ := E.d + 9
def room : ℕ := E.d + 16
def k1 : ℕ := E.room + E.cell.room
def tops : ℕ := E.last / 8
def width : ℕ := E.k1 + E.tops
def zero : Lin := among E.k1 E.tops (· = E.tops)
def D : Lin := number E.d 9 + (32 : ℤ) * (1 - E.zero) - (576 : ℤ) * E.cell.side
def B1 : Lin := pick E.k1 E.tops fun j => 2 ^ (32 * j)
def B2 : Lin := pick E.k2 7 (16 ^ ·)
def short : Lin := weighed (E.d + 5) 4 1 - E.cell.side
def rooms : List Never := match E.shape with
  | .store => let upper := E.high / 8; let a := state 30 7 + (upper + 1 : ℤ) * E.cell.outer
      let rows := (List.range 7).map (fun i => among 30 7 (· = i)) ++ [plane 36 - E.cell.outer]
      [under a rows E.k1 E.tops upper 0, under a rows E.k1 E.tops (upper + 1) (plane E.room),
        under (state 37 7) ((List.range 7).map fun i => among 37 7 (· = i)) E.k2 7 7 (plane (E.room + 1)), never (plane E.room) (plane (E.room + 1))]
  | .gate => [bitRule (E.cell.level + (40 : ℤ) * E.cell.outer + pick E.k1 E.tops (fun j => max (-87) (min (8 * j - E.high) 0)) + state E.k2 7 - (2 : ℤ) * number E.room 6)]
  | .decay => [never (1 - E.cell.outer) (among E.k1 E.tops (· < E.high / 8))]
  | .logistic => [never (1 - E.cell.outer) (among E.k1 E.tops (· < E.high / 8))]
  | .square => let upper := E.high / 8 - 1
      [never (1 - E.cell.outer) (among E.k1 E.tops (· < upper)), under Square.counted Square.rows E.k2 7 8 (plane E.room), never (among E.k1 E.tops (· = upper)) (plane E.room)]
  | .floor => let upper := E.high / 8; let a := state 30 7 + (upper + 1 : ℤ) * E.cell.outer
      let rows := (List.range 7).map (fun i => among 30 7 (· = i)) ++ [plane 36 - E.cell.outer]
      [under a rows E.k1 E.tops upper 0, under a rows E.k1 E.tops (upper + 1) (plane E.room),
        under (state 37 7) ((List.range 7).map fun i => among 37 7 (· = i)) E.k2 7 7 (plane (E.room + 1)), never (plane E.room) (plane (E.room + 1))]
  | _ => []
def rules : List Never := E.cell.rules ++ [hot E.k2 7, hot E.k1 E.tops, never E.zero (E.cell.side + number E.k2 7 + number E.d 9)] ++ E.rooms
/-- The bits that a binary root takes of it. -/
def hashed : List Lin := E.cell.hashed ++ planes E.d 9 ++ spelled E.k2 7 ++ spelled E.k1 E.tops ++ if E.shape = .fraction then planes 0 2 else []
def shift : ℕ := (-E.first).toNat
def second : Entry := ⟨.fraction, E.point + E.shift, 0, E.lastOfSecond, 0⟩
def ok : Bool := 10 + E.point ≤ E.first + 4 * E.last ∧ 8 ∣ E.last ∧ (0 < E.last ∧ (E.shape = .square → E.high % 8 = 0 ∧ 8 ≤ E.high) ∧ (E.shape = .logistic → E.high % 8 = 0) ∧ (E.shape = .whole → E.high = 0) ∧ (E.shape = .floor → E.high % 8 = 7 ∧ 64 ≤ E.high)) ∧ (∀ r ∈ E.rules, r.small E.width) ∧
  (E.shape = .store → E.high % 8 = 7 ∧ 64 ≤ E.high) ∧ (E.shape = .decay → E.high % 8 = 0) ∧ (E.shape = .fraction → E.high = 0)

variable (b : ℕ → ℤ)
def scale : ℚ := E.cell.E1.val b / 2 ^ E.cell.point * E.cell.E2.val b
def boundary : ℚ := E.cell.line.val b / 2 ^ E.cell.lineUnit + E.scale b * E.cell.edge.val b * 2 ^ E.cell.edgeUnit
def value : ℚ := E.scale b * (E.cell.size.val b * E.cell.rate.val b)
def squared : ℚ := E.cell.F2.val b * (E.cell.size.val b * E.cell.size.val b) / 2 ^ 42
def phi (S : ℚ) : ℚ := (S - E.boundary b) * (2 ^ E.first * E.B1.val b * E.B2.val b) - E.D.val b
def Laid : Prop := Bits b E.width ∧ ∀ r ∈ E.rules, r.val b = 0
/-- The planes b are a loose setting for the sum S. -/
structure Loose (S : ℚ) : Prop where
  laid : E.Laid b
  grid : ∃ n : ℤ, S - E.boundary b = n / 2 ^ E.point
  near : |E.phi b S - 1 / 2| ≤ 32
structure Strict (S : ℚ) : Prop extends E.Loose b S where
  phi : 0 ≤ E.phi b S ∧ E.phi b S < 1
  short : 0 ≤ E.short.val b ∧ E.short.val b ≤ 3
end Entry
def turnedEntry : Entry := ⟨.store, 680, 103, 240, 240⟩
def valueEntry : Entry := ⟨.store, 547, 103, 208, 208⟩
def scoreEntry : Entry := ⟨.decay, 269, 72, 144, 136⟩
def mixedEntry : Entry := ⟨.store, 326, 71, 120, 120⟩
def streamEntry : Entry := ⟨.store, 266, 103, 136, 136⟩
def gateEntry (routed : Bool) : Entry := if routed then ⟨.gate, 680, 104, 240, 240⟩ else ⟨.gate, 547, 104, 208, 208⟩
def neuronEntry (routed : Bool) : Entry := if routed then ⟨.store, 860, 135, 320, 320⟩ else ⟨.store, 727, 135, 288, 288⟩
def marginEntry : Entry := ⟨.sign, 547, 69, 208, 208⟩
def farEntry : Entry := ⟨.store, 336, 71, 128, 120⟩
/-- Of the rounded function. -/
def gapEntry : Entry := ⟨.sign, 133, 33, 72, 64⟩
/-- Of the frame with all kinds. -/
def wideEntry : Entry := ⟨.store, 266, 103, 136, 136⟩
def sigmoidEntry : Entry := ⟨.logistic, 547, 72, 208, 208⟩
def rankEntry : Entry := ⟨.either, 175, 33, 80, 80⟩
def shareEntry : Entry := ⟨.store, 332, 71, 128, 120⟩
def pickedEntry : Entry := ⟨.square, 266, 72, 136, 136⟩
def sharedEntry : Entry := ⟨.square, 547, 80, 216, 216⟩
def gatheredEntry : Entry := ⟨.store, 308, 111, 160, 152⟩
def scanGate : Entry := ⟨.gate, 680, 137, 272, 272⟩
def scanX : Entry := ⟨.store, 193, 71, 88, 88⟩
def scanWhole : Entry := ⟨.whole, 299, 0, 80, 80⟩
def scanMargin : Entry := ⟨.sign, 570, 69, 216, 216⟩
def scanGated : Entry := ⟨.floor, 654, 175, 312, 304⟩
def entries : List Entry := [turnedEntry, valueEntry, scoreEntry, mixedEntry, streamEntry, gateEntry false, gateEntry true, neuronEntry false, neuronEntry true, marginEntry, farEntry, gapEntry, wideEntry,
  sigmoidEntry, rankEntry, shareEntry, pickedEntry, sharedEntry, gatheredEntry, scanGate, scanX, scanWhole, scanMargin, scanGated]

/-- An entry on the planes from first on of a table that is so wide. Its parts are long tensors. -/
structure Site where
  entry : Entry
  table : Cell
  kind : String
  first : ℕ := 0
  width : ℕ := first + entry.width
namespace Site
variable (s : Site)
def name (role : String) : Nm := ⟨.long, s.table.table.layer, s.table.table.key ++ "/" ++ s.kind ++ "/" ++ role⟩
def part (role : String) (point : ℕ := 0) : Dy := .leaf (s.name role) s.table.ixs point
def form (f : Lin) : Ex := f.ex s.table s.first
def roles : List String := ["D", "B1", "B2", "B", "distance", "psi"] ++ match s.entry.shape with
  | .sign => [] | .fraction => ["line"] | .store => ["E1", "E2", "E", "size", "value", "edge"]
  | .decay => ["E1", "E2", "E", "size", "value", "line", "highest", "masked"] | .gate => ["E1", "E2", "E", "size", "value", "edge", "line", "rate", "mantissa"]
  | .square => ["E2", "size", "value", "edge", "F2", "mantissa"] | .logistic => ["E1", "E2", "E", "size", "value", "line", "rate", "mantissa"] | .either => []
  | .whole => ["line", "size", "highest"] | .floor => ["E1", "E2", "E", "size", "value", "edge"]
def value : Dy := s.part "value" s.entry.cell.valuePoint
def psi : Dy := s.part "psi" (s.entry.point + s.entry.shift)
def is (role : String) (f : Lin) : Dy := s.part role - s.form f
def scaled : List Dy := let c := s.entry.cell
  [s.part "E1" c.point - s.form c.E1 * .two (-c.point), s.is "E2" c.E2, s.part "E" c.point - s.part "E1" c.point * s.part "E2", s.is "size" c.size]
/-- The definitions of the cell's parts, and its boundary. -/
def parts : List Dy × Dy := let c := s.entry.cell; let E := s.part "E" c.point; let line := s.part "line" * .two (-c.lineUnit); let edge := E * s.part "edge" * .two c.edgeUnit
  match s.entry.shape with
  | .sign => ([], 0)
  | .fraction => ([s.is "line" c.line], line)
  | .store => (s.is "edge" c.edge :: (s.value - E * s.part "size") :: s.scaled, edge)
  | .decay => (s.is "line" c.line :: s.is "highest" c.highest :: s.is "masked" c.masked :: (s.value - E * s.part "size") :: s.scaled, line)
  | .gate => (s.is "line" c.line :: s.is "edge" c.edge :: s.is "rate" c.rate :: (s.part "mantissa" - s.part "size" * s.part "rate") :: (s.value - E * s.part "mantissa") :: s.scaled, line + edge)
  | .square => ([s.is "edge" c.edge, s.is "E2" c.E2, s.is "F2" c.F2, s.is "size" c.size, s.part "mantissa" - s.part "size" * s.part "size", s.value - s.part "F2" * s.part "mantissa" * .two (-42)],
      s.part "E2" * .two (-20) * s.part "edge")
  | .logistic => (s.is "line" c.line :: s.is "rate" c.rate :: (s.part "mantissa" - s.part "size" * s.part "rate") :: (s.value - E * s.part "mantissa") :: s.scaled, line)
  | .either => ([], 0)
  | .floor => (s.is "edge" c.edge :: (s.value - E * s.part "size") :: s.scaled, edge)
  | .whole => ([s.is "line" c.line, s.is "size" c.size, s.is "highest" c.highest], line)
def laid : Rules := { zero := s.entry.rules.map (·.ex s.table s.first), bits := [(s.table, s.width)] }
/-- **The rules of a site** whose sum is S. -/
def rules (S : Dy) : Both := let E := s.entry
  ⟨s.laid, [s.is "D" E.D, s.part "B1" E.shift - s.form E.B1 * .two E.first, s.is "B2" E.B2, s.part "B" E.shift - s.part "B1" E.shift * s.part "B2",
    s.part "distance" E.point - (S - s.parts.2), s.psi - (s.part "distance" E.point * s.part "B" E.shift - s.part "D" - .two (-1))] ++ s.parts.1, [(s.psi, 32)], []⟩
/-- The second entry, which a copy has. -/
def second (first width : ℕ) : Site := ⟨s.entry.second, ⟨{ s.table.table with key := s.table.table.key ++ "/second" }, s.table.ixs⟩, s.kind, first, width⟩
def strict (first width : ℕ) : Both := let z := s.second first width; .all [z.rules (s.psi + .two (-1)), { exact := { zero := [.whole (s.form s.entry.short - z.form (number 0 2))] } }]
def outs : List Dy := match s.entry.shape with | .sign | .fraction | .square | .either | .whole => [] | .decay => [s.value, s.part "highest", s.part "masked"] | _ => [s.value]
/-- The forms that all loose settings share. -/
def shared : List Dy := let c := s.entry.cell; List.map (.whole <| s.form ·) <| match s.entry.shape with
  | .sign | .fraction => [] | .store => [c.E1, c.E2, c.size] | .decay => [c.E1, c.E2, c.size, c.highest, c.masked] | .gate | .logistic => [c.E1, c.E2, c.size, c.rate]
  | .square => [c.E2, c.F2, c.size] | .either => [] | .whole => [c.size, c.highest] | .floor => [c.E1, c.E2, c.size]
def bits (L : World) (e : Env) (k : ℕ) : ℤ := s.table.bits L e (s.first + k)
end Site
/-- A prescribed table of one site, with further rules; and one of two. -/
def single (s : Site) (S : Dy) (more : List Dy := []) : Plate := let z := s.second 0 s.entry.second.width
  ⟨s.table, s.width, z.table.table :: (s.roles.map s.name ++ z.roles.map z.name), .all [s.rules S, { exact := { zero := more } }], s.strict 0 z.width, s.shared⟩
def double (s s' : Site) (S S' : Dy) : Plate := let n := s.entry.second.width; let w := n + s'.entry.second.width; let z := s.second 0 w; let z' := s'.second n w
  ⟨s.table, s.width, z.table.table :: [s, s', z, z'].flatMap fun s => s.roles.map s.name, .all [s.rules S, s'.rules S'], .all [s.strict 0 w, s'.strict n w], s.shared ++ s'.shared⟩
/-- A hashed table, of which only some forms are committed. -/
def Site.coded (s : Site) : Tab := let codes : Cell := ⟨{ s.table.table with key := s.table.table.key ++ "/codes" }, s.table.ixs⟩
  ⟨s.table, s.width, [], s.laid ++ { zero := s.entry.hashed.mapIdx fun k f => s.form f - codes.plane k }⟩
end KL.Bf16
