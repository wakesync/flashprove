-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The words of each token and head of a state space mixer: its step, decay, depth and windows (spec/MIXED.md, section 4).
Logarithms count octaves in units of 2 ^ -20. The curves are KL.Bf16.Mix.Scan's. -/
import Protocol.Mixed.Shape
import Protocol.Floats.Layer
namespace Readable.Mixed
open List hiding span
open Bfloat hiding matrices layerWords oracles
open Model hiding piece heads state words
open KL.Bf16.Mix (Curve)
open KL.Bf16.Mix.Scan (stepping decaying falling asking bases suits)
variable [M : Mixed] (name : String)

def keys : Axes := [keySpan, key]
def earlier (a : Tensor) : Tensor := a.rename position keys
def edge := axis "edge" 3
/-- The values of a digit of a position. A place holds at most 128. -/
def mark : Axes := let n := max M.spans 32; if n > 128 then [axis "marks" 2, axis "mark" (n / 2)] else [axis "mark" n]
def pairs (a : Axis) (b : Axes) (f : ℕ → ℕ → Bool) : P Tensor := do
  pure (← marking (a :: b) fun i => f (i / volume b) (i % volume b))
/-- Picks the key so far back, if it is in the slot. The distance goes by the index on more. -/
def lookingBack (more : Axes) (distance : ℕ → ℕ) : P Tensor := do
  let back := axis "back" 2; let n := M.spans
  let spans := (← pairs back [span] (· ≤ ·)) * (← mapOf [back, span] [keySpan] ((range (2 * n)).map fun i => i % n - i / n))
  let lags := (range (volume more * 32)).map fun i => (i % 32 + 64 - distance (i / 32)) % 64
  pure ((spans * (← mapOf (more ++ [pos]) [back, key] lags)).summed [back])

/-- A hashed table whose lanes are positions. -/
def bitTable (kind : String) (features : Axes) (wait : ℕ) (fields : List (String × ℕ)) (slots : Axes := []) : X Grid := do
  let t ← table s!"{name}/scan_{kind}" [] [slot, span] features slots pos fields (hashed := true) (fill := 256)
  closeAfter wait { tables := [t] }; pure t
/-- A one-hot has no plane for its state 0. Gives for f the form whose value in state j is f j. -/
abbrev States := (ℕ → ℚ) → Tensor
def statesOf (t : Grid) (field : String) : R States := do
  let planes := t.planes field; let first := planes.head!
  let pick : States := fun f =>
    t.form (fun p => if first ≤ p ∧ p < first + planes.length then f (p + 1 - first) - f 0 else 0) (f 0)
  t.bit (pick (min · 1)); pure pick
def States.among (x : States) (f : ℕ → Bool) : Tensor := x fun j => if f j then 1 else 0
def curveFields (c : Curve) (field : String) : List (String × ℕ) := c.turns.mapIdx fun i s => (s!"{field}{i}", s.width)
/-- Horner's rule on the piece's coefficients at r. Each step lies in a field, whose top bits go on. -/
def curve (c : Curve) (t : Grid) (field : String) (piece : States) (r : Tensor) : R Tensor :=
  c.turns.zipIdx.foldlM (init := piece (c.first[·]!)) fun q (s, i) => do
    let laid := t s!"{field}{i}"
    rule (laid - (q * r.from (c.places - s.read) + piece (s.coefs[·]! * 2 ^ s.read + (2 * s.raised + 1) * 2 ^ (s.cut - 1))))
    pure (laid.from s.cut - s.raised)
def spelledLog (c : Curve) (octave : Tensor) (piece : States) (r : Tensor) : Tensor :=
  two c.places * piece (↑) + r + two 20 * octave

/-- The step's logarithm. A piece, a power and r name the cell of its argument t, and margins show that t lies there. -/
def stepLog (n : Normed) (s : Grid) : X Tensor := do
  let count := M.sizes.heads; let seats := splitAxis "side" (roundUp (2 * count) 128) [4, 32]; let sides := either :: scanHeads
  let [margin] ← siteTable s!"{name}/scan_margins" [KL.Bf16.scanMargin] seats (hashed := true) | throw "margins"
  closeAfter 0 { tables := [margin.table] }
  let piece ← statesOf s "piece"; let power ← statesOf s "power"
  let first := piece.among (· = 0); let last := piece.among (· = 30)
  s.zeroProducts ((range 13).map fun e => (power.among (· = e), piece.among (!suits · e)))
  s.zeroProduct (first + last) (s "r")
  let width := power (2 ^ ·)
  let t := ((n.tensor * (← read name "scan_step")).summed channels + (← read name "scan_bias")) * 12102203 * two (-23)
  let inCell := t - (piece (bases[·]!) * two 22 + s "r") * width * two (-22)
  let room := (← numbers [either] [1, 0]) * (first * two 273) +
    (← numbers [either] [0, 1]) * ((width - first * 8) * two (-22) + last * two 273)
  margin.equals (((← mapOf sides seats (range (2 * count))) * ((← numbers [either] [1, -1]) * inCell + room)).summed sides)
  exact (((← marking seats (· / count = 1)) * margin.form margin.entry.zero).summed seats)
  pure ((← curve stepping s "log" piece (s "r")) + two 20 * power (↑))
/-- 2 ^ (log + rate) in units of 2 ^ -48. It is 0 under -30 octaves, and clears all windows from 5 on. -/
def decay (log : Tensor) (k : Grid) : X Tensor := do
  let octave ← statesOf k "octave"; let full := octave.among (· = 36)
  k.zeroProducts [(octave.among (· ≠ 0), k "below"), (1 - full, k "above")]
  let part ← statesOf k "piece"
  exact (log + (← read name "scan_rate").summed [piece] * two 20 -
    spelledLog decaying (octave (· - 31) - k "below" + k "above") part (k "r"))
  pure ((← curve decaying k "decay" part (k "r")) * octave (fun j => if j % 36 = 0 then 0 else 2 ^ (j - 1)) +
    full * (24 * two 48))
/-- The walk along a text. Returns the depth without its low bits, and each key's window: 2 ^ -8 to the number of jumps since,
or 0 from three on. An age counts the tokens since a window's first. The marks spell that one, or 0 if it is the token itself. -/
def walk (decay : Tensor) (d marks : Grid) : R (Tensor × Tensor) := do
  let octave ← statesOf d "depth"; let piece ← statesOf d "depth_piece"; let jump ← statesOf d "jump"
  let depth := spelledLog asking (octave (↑)) piece (d "depth_r")
  rule (d "u" - (← curve asking d "query" piece (d "depth_r")) * octave fun j => 2 ^ (7 - j))
  let digits : List ℤ := (range 3).map fun k => 4 ^ (k * positions.size)
  let before := (range 3).map (d s!"age{·}")
  let kept (values : List ℤ) := jump fun j => (values.drop j).sum
  let high := marks "high"; let low := marks "low"; let n := volume mark
  let place : Tensor := (← numbers [span] ((range M.spans).map (32 * ·))) + (← counting [pos])
  let ages := place * kept digits - ((← numbers [edge] digits) * (← counting mark) * (32 * high + low)).summed (edge :: mark)
  let last ← lookingBack [] 1; let previous (a : Tensor) := (last * earlier a).summed keys
  rule ((high + 2 * n * low).summed mark - 1 - 2 * n)
  if n > 32 then rule (((← marking mark (· > 31)) * low).summed (edge :: mark))
  rule (ages - added ((range 3).map fun k => jump.among (· = k) * weighed (digits.drop k) (before.map (· + 1))))
  rule (weighed digits before - previous ages)
  let fine := depth * two 28 + d "low"; let opening : Tensor := (← marking [span] (· = 0)) * (← marking [pos] (· = 0))
  rule (fine + jump (↑) * two 51 - previous fine - (1 - opening) * decay - opening * (24 * two 48))
  let ahead := (high * (← pairs keySpan mark (· < ·))).summed mark +
    (high * (← pairs keySpan mark (· = ·))).summed mark * (low * (← pairs key mark (· < ·))).summed mark
  let same ← pairs keySpan [span] (· = ·); let past := (← pairs keySpan [span] (· < ·)) + same * (← pairs key [pos] (· < ·))
  let drops := [65280, 255, 1]
  pure (depth, same * (← pairs key [pos] (· = ·)) +
    (kept drops * past - ((← numbers [edge] drops) * ahead).summed [edge]) * two (-16))

/-- About 2 ^ -depth; 2 ^ (log + depth) as a power of two and a mantissa; the mantissa's inverse; and the windows. -/
structure Steps where
  (query octave up down windows : Tensor)
def steps (n : Normed) : X Steps := do
  let rising := KL.Bf16.Mix.Scan.rising
  let s ← bitTable name "steps" scanHeads 0
    ([("piece", 30), ("power", 12), ("r", 22)] ++ curveFields stepping "log" ++ [("key", 62)])
  let k ← bitTable name "curves" scanHeads 1 ([("key_piece", 15), ("key_r", 16)] ++ curveFields rising "up" ++
    curveFields falling "down" ++ [("octave", 36), ("below", 8), ("above", 8), ("piece", 7), ("r", 17)] ++
    curveFields decaying "decay")
  let d ← bitTable name "state" scanHeads 0 ([("low", 28), ("depth_r", 16), ("depth_piece", 15), ("depth", 7)] ++
    curveFields asking "query" ++ [("u", 20), ("jump", 4)] ++ (range 3).map (s!"age{·}", positions.size))
  let marks ← bitTable name "marks" (scanHeads ++ edge :: mark.dropLast) 0 [("high", 1), ("low", 1)] [mark.getLast!]
  let log ← stepLog name n s
  let (depth, windows) ← walk (← decay name log k) d marks
  let octave ← statesOf s "key"; let piece ← statesOf k "key_piece"
  rule (log + depth - spelledLog rising (octave (· - 40)) piece (k "key_r"))
  pure ⟨(d "u").scaled (1 / 2 ^ 19), (octave (2 ^ ·)).scaled (1 / 2 ^ 40),
    (← curve rising k "up" piece (k "key_r")).scaled (1 / 2 ^ 13),
    (← curve falling k "down" piece (k "key_r")).scaled (1 / 2 ^ 14), windows⟩
end Readable.Mixed
