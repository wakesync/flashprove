-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tables and constraints of attention. -/
import Protocol.Norm
namespace Readable.Model
open List
open KL.Ten (Heads Soft)
variable [M : Model] (name : String) (L : Layer)

/-- A key's position in its span. -/
def key := axis "key" 32
def other := axis "other" 2
/-- Public arrays on the positions: the first one, the others, and the angles of the rotation. -/
structure Common where
  (first notFirst cos sin swap : Tensor)
def swapping : P Atom := numbers [pair, other] [0, -1, 1, 0]
def Common.rotated (C : Common) (y : Tensor) := C.cos * y + C.sin * (C.swap * y.rename [pair] [other]).summed [other]
/-- The first position has committed sums for k and v. -/
def Common.opened (C : Common) (sums first : Tensor) := C.notFirst * sums + C.first * first
def headWeights : R (List Atom) := ["q", "k", "v", "first_k", "first_v"].mapM fun key => weight s!"{name}/{key}"
def headSums (stream : Stream) (w : Tensor) := (stream.features * w).summed (features M.settings.code)
/-- round(scale y / 2 ^ shift), a whole number of 15 bits (KL.Ten.query, key). -/
def rounded (name : String) (t : Grid) (y : Tensor) (H : Heads) (queries : Axes) : R Tensor := do
  let scale : Tensor ← numbers (queries ++ allHeads ++ coordinate) H.scale.toList
  let x ← store name ((scale * y + 2 ^ (H.shift - 1) - t "rest") / (2 ^ H.shift : ℕ)) (queries ++ keyAxes)
  t.whole x 15; pure x
structure Projected where
  (q k v : Tensor) (tables : List Grid)
/-- q and k are scaled and rounded, and v is rounded and clamped. -/
def project (q k v : Tensor) : R Projected := do
  let queries ← byToken s!"{name}/queries" queryAxes [("rest", L.q.shift)]
  let keys ← byToken s!"{name}/keys" keyAxes
    [("rest", L.k.shift), ("low", L.v.shift), ("code", L.v.bits), ("excess", L.v.excess + 1)]
  let cell := L.v.bits - L.v.top; let value := keys "code" - 2 ^ (L.v.bits - 1)
  let whole := value + 2 ^ cell * (← clamp keys ((keys "code").from cell) false)
  keys.rule (v + 2 ^ (L.v.shift - 1) - (keys "low" + 2 ^ L.v.shift * whole))
  pure ⟨← rounded s!"{name}/q" queries q L.q [query], ← rounded s!"{name}/k" keys k L.k [], ← store s!"{name}/v" value keyAxes,
    [queries, keys]⟩

/-- Scores lie in tiles of 32 x 32, one for each span of queries and span of keys that isn't later. -/
def triangle (spans : ℕ) : List (ℕ × ℕ) := (range spans).flatMap fun row => (range (row + 1)).map (row, ·)
def laterKeys (tile : Axis) (spans : ℕ) : R Tensor :=
  return (← numbers [tile] ((triangle spans).map fun (a, b) => if a = b then 1 else 0)) *
    (← marking [pos, key] fun i => i / 32 < i % 32)
/-- The curve of exp in cells (KL.Ints.Cells; FUNCTION.md, "Cells"). The argument is gap + 1 + 2 ^ cell x (units - top - the
lengths of the code's planes), and top marks 0. The first rule admits only listed codes. Returns it and the value's factors. -/
def cells (t : Grid) (c : KL.Ints.Cells) : R (Tensor × Tensor × Tensor) := do
  let code := (t "code").bits; let gap := t "gap"; let read := (gap.from (c.cell - 6)).bits
  t.zeroProducts ((((code ++ (gap.from c.cell).bits).zip c.rule).filter (·.2.any (· ≠ 0))).map fun (x, row) =>
    (x, weighed row code))
  t.zeroProduct (added code) (gap.from (c.cell + c.pins))
  t.zeroProduct (t "top") (2 ^ c.cell - 1 - gap.slice 0 c.cell +
    added (code.mapIdx fun i y => if c.units.head!.1.testBit i then 1 - y else y))
  let argument := gap + 1 + 2 ^ c.cell * (c.units.length - t "top" - weighed c.lengths code)
  t.zeroProduct (t "top") argument
  gates t (c.gates.map fun (one, low) => one + weighed low read)
  pure (argument, weighed c.coarse code, c.one + weighed c.low read + weighed c.high (code ++ t "top" :: (t "gates").bits))
/-- A score's gap under its row's top gives its weight. Returns the table, the gap and the weight. -/
def scoreCells (exp : KL.Ints.Cells) (tile chunk : Axes) (planes : ℕ) : R (Grid × Tensor × Tensor) := do
  let t ← table s!"{name}/scores" [slot] ((tile ++ pos :: heads).diff chunk) chunk [query] key
    [("gap", planes), ("code", exp.size), ("top", 1), ("gates", exp.gates.length)] (align := 8)
  let (gap, coarse, fine) ← cells t exp
  let on := card :: slot :: tile ++ pos :: query :: heads ++ [key]
  pure (t, gap, ← stored s!"{name}/P" ((← stored s!"{name}/coarse" coarse on) * (← stored s!"{name}/fine" fine on)) on)
/-- A later key's gap counts from the ceiling, which sets its last plane. low is the top less the ceiling. -/
def underCeiling (t : Grid) (ceiling low later scores gap : Tensor) : R Unit := do
  t.rule (ceiling + low - later * low - scores - gap)
  t.rule ((t "gap").bits.getLast! - later)
/-- The most by which a rotation makes a pair longer. -/
def stretch : ℤ := ((M.settings.cos.zipWith (· ^ 2 + · ^ 2) M.settings.sin).foldl max 1 - 1).sqrt + 1
/-- A score is at most boost x the lengths of q and k. Each is at most reach x its stretch / 2 ^ shift, plus 11 for roundings.
The ceiling lies past the window of exp, by a plane that no other gap reaches. -/
def bounded (A : Soft) (exp : KL.Ints.Cells) (q k : ℤ) : Bool :=
  let length (H : Heads) (x : ℤ) (i : ℕ) := H.reach[i]! * x / 2 ^ H.shift + 11
  let products := (range (volume (query :: allHeads))).map fun i => length L.q q i * length L.k k (i % volume allHeads)
  A.bound = L.boost * products.foldl max 0 ∧
    A.ceiling = 2 ^ max (2 * A.bound).toNat.size (exp.cell + exp.pins) + A.bound + exp.units.length * 2 ^ exp.cell + 1
/-- The word top is the row's largest score plus the bound. -/
def rowWords (A : Soft) (ties : ℕ) : R Grid :=
  words s!"{name}/heads" (query :: heads) [("top", A.top), ("ties", ties), ("m", A.m), ("rest", A.rest), ("room", A.rest)]
/-- By row: the keys at the top, the weights, and the values under these. -/
abbrev Totals := Tensor × Tensor × Tensor
/-- o less 128, which only matches the planner. -/
def lowered (code : Grid) : Tensor := code "code" - 2 ^ 15 - 128
/-- KL.Ten.Soft.attend: some key reaches the top, m is scale / (coarser x total), rounded (down if near is 0), and o is
coarser x m x mix / 2 ^ shift, rounded. Returns the tables of o and of what its rounding drops, and o. -/
def average (row : Grid) (totals : Totals) (coarser : Tensor := 1) : R (Grid × Grid × Tensor) := do
  let (marks, total, mix) := totals; let A := L.soft; let twice := row "rest" + row "room" + 1
  rule (marks - 1 - row "ties")
  rule (2 * coarser * total - twice)
  rule ((2 * row "m" - A.near) * twice + 2 * row "rest" - 4 * (← numbers (query :: allHeads) L.scale.toList))
  let code ← byToken s!"{name}/o" queryAxes [("code", 16)] 0 (hashed := true)
  let o : Tensor := (← store s!"{name}/o/value" (lowered code) queryAxes) + 128
  let mix ← store s!"{name}/mix" mix queryAxes
  let rest ← byToken s!"{name}/o/rest" queryAxes [("low", A.shift)] queryAxes.length
  rest.rule (coarser * row "m" * mix + 2 ^ (A.shift - 1) - rest "low" - 2 ^ A.shift * o)
  pure (code, rest, o)

/-- The heads' output, the hashed tables that close last, and what the next stages close. Long requests have stages ahead of the
layer's own, further ones behind it, and tables under a root of their own. -/
structure Attended where
  (o : Tensor) (hashed : List Grid) (closings : List Closing)
  (ahead : ℕ := 0) (behind : List Closing := []) (apart : List Grid := [])
/-- **Attention**, with the public arrays that all layers read. -/
def attention [Q : Seating] : R (String → Layer → Stream → R Attended) := do
  let tiles := triangle M.spans; let tile := axis "tile" tiles.length; let keySpan := axis "keyspan" M.spans
  let angles (x : Array ℤ) := return byPosition (← numbers (position ++ coordinate) (x.take (64 * positions)).toList)
  let C : Common := ⟨← Q.once (byPosition (← marking position (· = 0))), ← Q.once (byPosition (← marking position (· ≠ 0))),
    ← angles M.settings.cos, ← angles M.settings.sin, ← swapping⟩
  let both : Tensor ← mapOf [tile] [span, keySpan] (tiles.map fun (row, column) => row * M.spans + column)
  let ofRow : Tensor ← mapOf [tile] [span] (tiles.map (·.1))
  let unseen := (← laterKeys tile M.spans) + (← Q.foreign both [tile] keySpan)
  let asKey (x : Tensor) := x.rename position [keySpan, key]; let most := stretch
  return fun name L stream => do
    let A := L.soft; let w ← headWeights name
    let some exp := A.cells | throw "exp is a curve in cells"
    require (exp.direct ∧ exp.rule.length ≤ exp.size + exp.pins) "the cells of exp"
    require (if L.rotary then bounded L A exp most most else bounded L A exp 1 1) "the bound on scores"
    let opened (i : ℕ) := C.opened (headSums stream w[i]!) w[i + 2]!
    let rotated (x : String) (y : Tensor) (axes : Axes) : R Tensor :=
      if L.rotary then return C.rotated (← store s!"{name}/{x}/sum" y axes) else pure y
    let H ← project name L (← rotated "q" (headSums stream w[0]!) queryAxes) (← rotated "k" (opened 1) keyAxes) (opened 2)
    let row ← rowWords name A (positions - 1).size
    let (t, gap, weights) ← scoreCells name exp [tile] (if positions > 2048 then heads else []) A.far
    underCeiling t A.ceiling ((ofRow * (row "top" - A.bound - A.ceiling)).summed [span]) unseen
      (L.boost * (both * H.q * asKey H.k).summed (span :: keySpan :: pair :: coordinate)) gap
    let (code, rest, o) ← average name L row ((ofRow * t "top").summed [tile, key], (both * weights).summed [tile, keySpan, key],
      (both * weights * asKey H.v).summed [tile, keySpan, key])
    pure { o := o.named s!"{name}/o/raised", hashed := [row, code]
           closings := [{ tables := [rest] }, { tables := [t] }, { tables := H.tables }, { weights := w }] }
end Readable.Model
