-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Ways to lay an integer in planes so that a non-linear function of it is a form, or a product of a few
(functions/super/FUNCTION.md; the numbers and the functions themselves are KL.Super's). -/
import Protocol.Relation
import KL.SuperF
import KL.ReachMambaF
namespace Readable.Menu.Hybrid
open List
open KL.Nemotron (Pieces)
open KL.Super (Silu Doubling Lower Curve Cut Box)

abbrev Fields := List (String × ℕ)
def inField (name : String) (fields : Fields) : Fields := fields.map fun (key, n) => (s!"{name}_{key}", n)
/-- The fields of a table whose names begin so. The constraints of a hashed one join no later than the table latest. -/
structure Part where
  (grid : Grid) (start : String := "") (latest : Option Grid := none)
instance : CoeFun Part fun _ => String → Tensor := ⟨fun t name => t.grid (t.start ++ name)⟩
namespace Part
variable (t : Part)
def part (name : String) : Part := { t with start := s!"{t.start}{name}_" }
def rule (a : Tensor) : R Unit := if t.grid.table.hashed then Readable.rule a (latest := t.latest.toList) else t.grid.rule a
def store (name : String) (a : Tensor) : R Atom := stored s!"{t.grid.table.name}/{name}" a t.grid.sized
/-- The field holds a. -/
def hold (name : String) (a : Tensor) : R Tensor := do t.rule (t name - a); pure (t name)
end Part
def _root_.Readable.Tensor.top (a : Tensor) (n := 1) : Tensor := a.from (a.bits.length - n)
/-- The value that is listed for the marked piece. -/
def pick (markers : List Tensor) (values : List ℤ) : Tensor :=
  added (((values.zip markers).filter (·.1 ≠ 0)).map fun (v, m) => (v : Tensor) * m)
def flags {α : Type} (l : List α) (f : α → Bool) : List ℤ := l.map fun x => if f x then 1 else 0
/-- An offset has no bits past the width of its piece. -/
def silence (t : Part) (markers : List Tensor) (widths : List ℕ) (bits : List Tensor) : R Unit :=
  widths.eraseDups.sortBy.dropLast.forM fun w => t.grid.zeroProduct (pick markers (flags widths (· = w))) (added (bits.drop w))
variable (t : Part)

/-! ## Rounding and division -/
/-- The nearest integer to a / 2 ^ cut, for |a| < 2 ^ total. The field value has total + 1 planes. -/
def round (total cut : ℕ) (a : Tensor) : R Tensor :=
  return (← t.hold "value" (a + 2 ^ total + 2 ^ (cut - 1))).from cut - 2 ^ (total - cut)
/-- The same for a + plus, with only the field rest laid. The quotient is stored and shown to be whole. -/
def shift (name : String) (a : Tensor) (bits : ℕ) (plus : Tensor := 0) : R Atom := do
  let cut := (t "rest").bits.length
  let x ← t.store name ((a + (plus + 2 ^ (cut - 1) - t "rest")) / (2 ^ cut : ℕ))
  let x := { x with reach := min 88 (126 - cut) }
  t.grid.whole x bits; pure x
def divideFields (quotient divisor : ℕ) : Fields := [("quotient", quotient), ("rest", divisor), ("room", divisor)]
/-- ⌊n / d⌋ -/
def divide (n d : Tensor) : R Tensor := do
  let divisor := t "rest" + t "room" + 1
  t.rule (divisor - d)
  t.rule (t "quotient" * (if t.grid.table.hashed then divisor else d) + t "rest" - n); pure (t "quotient")
def rootFields (bits cut : ℕ) : Fields := [("less", bits), ("over", 2 * cut + bits + 1), ("under", bits + 1)]
/-- The least r with (2 ^ cut r) ^ 2 > a. -/
def root (cut : ℕ) (a : Tensor) : R Tensor := do
  t.rule (4 ^ cut * (t "less" * t "less") + t "over" - a)
  t.rule ((t "over").from (2 * cut) + t "under" - 2 * t "less"); pure (t "less" + 1)
def stepFields (C : Cut) : Fields :=
  let room := C.top + 14 + (C.grain - 1).size; [("step", C.cap + 1), ("excess", C.top), ("under", room), ("over", room)]
/-- The least d with grain n d ^ 2 > squares. The field step holds d under a cap. -/
def step (C : Cut) (n squares : Tensor) : R Tensor := do
  let d := t "step" + t "excess"; let grain := C.grain * n
  t.grid.zeroProduct (added (t "excess").bits) (added ((t "step").bits.map (1 - ·)))
  t.rule (grain * (d * d) - 1 - t "under" - squares)
  t.rule (t "under" + t "over" + 1 - grain * (2 * d - 1)); pure d

/-! ## Pieces -/
def between (edges : List ℤ) : Pieces :=
  let widths := edges.zipWith (fun a b => (b - a).toNat.log2) edges.tail
  ⟨edges.dropLast, widths, widths.foldl max 0, edges.length - 2⟩
def below (n : ℕ) : Pieces := between ((range (n + 1)).map (↑))
def pieceFields (P : Pieces) : Fields := [("offset", P.widest), ("marker", P.last)]
/-- An integer as the start of a piece plus an offset. The first piece has no marker. Returns the integer and all markers. -/
def pieces (P : Pieces) : R (Tensor × List Tensor) := do
  let laid := (t "marker").bits; let markers := (1 - added laid) :: laid
  t.grid.bit (added laid); silence t markers P.widths (t "offset").bits
  pure (pick markers P.starts + t "offset", markers)
/-- A function in straight pieces. Under the grid it reads further bits, with shorter slopes. -/
def curve (C : Curve) (a : Tensor) : R Tensor := do
  let (argument, markers) ← pieces t C.knots; t.rule (argument - a)
  pure (pick markers C.slopes * (t "offset").from C.cut + pick markers C.constants +
    if C.closer = 0 then 0 else pick markers (C.slopes.map (· / 2 ^ C.closer)) * (t "offset").slice (C.cut - C.closer) C.cut)
def doublingFields (D : Doubling) : Fields :=
  ("fine", 22 - D.coarse) :: inField "step" (pieceFields (below (2 ^ D.coarse))) ++ inField "octave" (pieceFields D.octaves)
structure Power where
  (argument octave within : Tensor) (byOctave : (ℤ × ℕ → ℤ) → Tensor) (steps : List Tensor)
def Power.value (x : Power) : Tensor := x.byOctave (2 ^ ·.2 / 2) * x.within
/-- 2 ^ a as two factors: one for the octave, and one that is listed by steps and rises within a step. -/
def doubling (D : Doubling) (a : Tensor) : R Power := do
  let (step, steps) ← pieces (t.part "step") (below (2 ^ D.coarse)); let (octave, octaves) ← pieces (t.part "octave") D.octaves
  let argument := t "fine" + 2 ^ (22 - D.coarse) * step + 2 ^ 22 * octave
  t.rule (argument - a)
  pure ⟨argument, octave, pick steps D.steps + (t "fine").top D.read, (pick octaves <| D.octaves.starts.zipIdx.map ·), steps⟩
/-- With eight more octaves below, if further. -/
def lowered (L : Lower) (further : Bool) : Doubling := let P := L.plain.octaves
  if further then { L.plain with octaves := ⟨(L.low - 72) :: (range 8).map (L.low - 8 + ·) ++ P.starts.tail,
    6 :: replicate 8 0 ++ P.widths.tail, 6, P.last + 8⟩ } else L.plain
/-- Its value as products and a form. Four of these octaves have a shorter second factor, and four their means. -/
def Power.lower (x : Power) (L : Lower) (further : Bool) : Tensor × Tensor := if !further then (x.value, 0) else
  (x.byOctave (2 ^ ·.2 / 2 ^ 9) * x.within +
    x.byOctave (Lower.factor <| ·.2 - 1) * pick x.steps (x.steps.mapIdx fun i _ => L.short i), x.byOctave (L.mean <| ·.2 - 1))
def shorterFields : Fields := inField "choice" (pieceFields (below 48)) ++ [("under", 50), ("over", 50)]
open KL.Super.Shorter in
/-- The largest listed factor that brings a row with these squares under a length, and the octaves that it takes off. -/
def shorter (squares : Tensor) : R (Tensor × Tensor) := do
  let (_, markers) ← pieces (t.part "choice") (below 48); let listed (f : ℕ → ℤ) := pick markers ((range 48).map f)
  t.rule (listed floor + t "over" - squares)
  t.rule (t "under" + t "over" + 1 + listed floor - listed (floor <| · + 1)); pure (listed factor, listed exponent)
def siluFields (S : Silu) : Fields := [("offset", S.total), ("marks", (S.runs.map (1 + ·.more.length)).sum - 1), ("sign", 1),
  ("past", 1), ("shift_rest", S.shift)]
/-- silu(u) = u / 2 + slope (u - zero). A run of pieces has a marker and bits that number its pieces; each such mark adds to
start, slope and zero. All three are odd in u, so every plane is laid XOR the sign. Past the last piece the curve is level. -/
def silu (S : Silu) (a : Tensor) : R Atom := do
  let sign := t "sign"; let past := t "past"; let one := 1 - 2 * sign
  let offset := (t "offset").bits.map (· - sign); let laid := (t "marks").bits.map (· - sign)
  let firsts := (S.runs.map (1 + ·.more.length)).scanl (· + ·) 0 |>.dropLast
  let later := added (firsts.tail.map (laid[· - 1]!)); let marks := (one - later) :: laid
  t.grid.bit (sign + later); silence t (firsts.map (marks[·]!)) (S.runs.map (·.width)) offset
  for (run, first) in S.runs.zip firsts do
    unless run.more.isEmpty do t.grid.zeroProduct (one - marks[first]!) (added ((marks.drop (first + 1)).take run.more.length))
  t.grid.zeroProduct past (sign + 1 - (t "marks").top)
  t.grid.zeroProduct (1 - past - sign) (added ((t "offset").bits.drop (S.cut + S.held)))
  let start := pick marks (S.runs.flatMap fun r => r.start :: r.more.mapIdx fun i _ => 2 ^ (r.width - S.cut + i)) +
    2 ^ S.held * past
  let slope := pick marks (S.runs.flatMap fun r => r.slope :: r.more.map (·.1)) - 2 ^ S.slope * past
  let zero := pick marks (S.runs.flatMap fun r => r.zero :: r.more.map (·.2)) + 2 * S.most * past
  let number (low n : ℕ) (f : ℕ → ℤ) := pick (offset.drop low) ((range n).map f)
  t.rule (2 ^ S.cut * start + number 0 S.total (2 ^ ·) - sign - a)
  let u := start + number S.cut S.held (2 ^ ·)
  shift (t.part "shift") "silu" ((← t.store "slope" slope) * (← t.store "lever" (u - zero)))
    ((S.most.toNat + 1) * 2 ^ (S.slope - S.shift)).size
    (2 ^ (S.slope - 1) * u + number (S.cut - S.slope) S.slope fun i => (2 ^ i + 1) / 2)

/-! ## Limits -/
def boxFields (X : Box) : Fields := [("top", X.held), ("excess", X.excess)]
/-- A number's highest bits are held in range. Returns what that took off, whose sign is the top bit's. -/
def box (X : Box) : R Tensor := do
  let up := (t "top").top
  t.grid.zeroProduct (added ((t "excess").bits.map (· + up - 1))) (added ((t "top").bits.dropLast.map (up - ·)))
  pure (2 ^ X.low * (t "excess" - (2 ^ X.excess - 1) * (1 - up)))
def clampFields (total cut bits : ℕ) : Fields := [("low", cut + bits - 1), ("top", 2), ("excess", total + 1 - cut - bits)]
/-- The nearest integer to a / 2 ^ cut. Its two highest bits stay at their limit. -/
def clamp (cut : ℕ) (a : Tensor) : R Tensor := do
  let low := (t "low").bits.length
  t.rule (t "low" + 2 ^ low * (t "top" - 2 + (← box t ⟨0, 2, (t "excess").bits.length, 2⟩)) - (a + 2 ^ (cut - 1)))
  pure ((t "low").from cut + 2 ^ (low - cut) * (t "top" - 2))
def rectifierFields : Fields := [("low", 13), ("plus", 8), ("minus", 10), ("held", 1)]
/-- max(a, 0) ^ 2 by the tangent at the nearest of 256 points, read at 64 places. Past the last point its tangent is read. -/
def rectifier (a : Tensor) : R Tensor := do
  let ones := added (t "plus").bits
  t.grid.zeroProduct (t "held") (8 - ones); t.grid.zeroProduct (ones - 8 * t "held") (added (t "minus").bits)
  t.rule (t "low" + 2 ^ 13 * (t "plus" - t "minus" + 2 ^ 10 * t "held") - (a + (2 ^ 12 + 2 ^ 6)))
  pure (t "plus" * (2 ^ 5 * (t "plus" - 1) + (t "low").top 6))
def mirrorFields : Fields := [("low", 12), ("size", 8)]
/-- The same with only the point's size laid. The point is what the low bits leave of a, and (size + point) (size - point) = 0. -/
def mirror (a : Tensor) : R Tensor := do
  let plus : Tensor ← t.store "plus" ((a + (2 ^ 11 + 2 ^ 6) + (2 ^ 12 * t "size" - t "low")) / (2 ^ 13 : ℕ))
  t.rule (plus * (← t.store "minus" (t "size" - plus)))
  pure (plus * (← t.store "lever" (2 ^ 4 * plus + ((t "low").top 5 - 2 ^ 4))))
end Readable.Menu.Hybrid
