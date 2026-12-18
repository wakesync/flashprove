-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The words of each token and head of a state space block: its weights, the edges of its windows, and its gain. -/
import Protocol.Hiding.Cuts
namespace Readable.Menu.Hybrid
open List Model
open KL.Super
variable [M : Outline] [B : Bounds] (L : Sharing) (m : View) (w : String → Tensor)

def window := axis "window" 2
def edge := axis "edge" 2
def mark := axis "mark" 32
/-- 1 where the position so far back, by less than a span, lies before the request's start. back goes by the index on more. -/
def beforeStart (more : Axes) (back : ℕ → ℕ) : P Atom := do
  Sharing.once ((← L.starts) * (← marking (more ++ [pos]) fun i => i % 32 < back (i / 32)))
    (card :: slot :: more ++ position)
/-- Picks the key so far back, unless it is before the request's start. -/
def lookingBack (more : Axes) (back : ℕ → ℕ) : P Tensor := do
  let along ← Sharing.once (1 - (← beforeStart L more back)) (card :: slot :: more ++ position)
  return (← mapOf (more ++ position) keys
    ((range (volume more * positions)).map fun i => i % positions - back (i / positions))) * along
/-- The taps of a convolution, the token before, a request's first token, and a token's number. -/
structure Behind where
  (recent last opening : Tensor) (number : P Tensor)
def behind : P Behind :=
  return ⟨← lookingBack L [tap] (3 - ·), ← lookingBack L [] 1, ← beforeStart L [] 1, (↑) <$> counting position⟩
/-- The digits of a position: name, unit, the keys' axes and their digit there. In a long text a span's number has two. -/
def spanDigits : Axes := [axis "upper_span" (ceilDiv M.spans 32), axis "high_span" 32]
def edgeDigits : List (String × ℕ × Axes × List ℕ) := (if far then [("top", positions, keyChunks, B.order)] else []) ++
  (if M.spans ≤ 32 then [("high", 32, keySpan), ("low", 1, key)] else [("upper", 1024, spanDigits[0]!),
    ("high", 32, spanDigits[1]!), ("low", 1, key)]).map fun (name, unit, a) => (name, unit, [a], range a.size)
def jumps := between [0, 1, 2, 18]
/-- Only these words are hashed. The total, the age and the length of the bucket before each lie in one of several fields,
by the next token's jump, so that what it takes over is a form. -/
def stateFields : Fields := ("depth", 32) :: inField "jump" (pieceFields jumps) ++ [("forced", 1), ("slack", 2)] ++
  inField "coming" (pieceFields (below 3)) ++ [("gain", 42), ("kept_total", 39), ("lost_total", 39)] ++
  ["kept_age", "moved_age", "lost_age", "kept_length", "lost_length"].map (·, positionBits) ++ [("deeper", far.toNat)]
variable (s : Part)
def depth : Tensor := s "depth" + 2 ^ 32 * s "deeper"
/-- The skip over the gain, and whether the gain is a bucket or more over its floor. -/
def gain (lift : Tensor) : R (Tensor × Tensor) := do
  let above := between [0, 8, 72]
  let t ← words m "gain_words" mixerHeads (inField "power" (doublingFields gaining) ++ inField "above" (pieceFields above) ++
    inField "skip" (divideFields 45 13)) (hashed := false)
  let power ← doubling (t.part "power") gaining ((depth s).from 4 + lift)
  s.rule (power.value - s "gain")
  t.rule ((← pieces (t.part "above") above).1 - (power.octave - w "floor"))
  let skip := w "skip" * power.byOctave fun (octave, _) => 2 ^ (41 - octave.toNat)
  pure ((← divide (t.part "skip") (skip + 2 ^ 44 * power.within) power.within) - 2 ^ 44, t "above_marker")
/-- The walk along a text (KL.Super.walk). Returns a key's weights in the token's bucket and in the next, and both edges. -/
def recurrence (back : Behind) (argument height high : Tensor) : R (Tensor × Tensor × Tensor) := do
  let rate := 2 ^ 4 * w "rate"; let previous (a : Tensor) := (back.last * earlier a).summed keys
  let decaying := lowered fading far; let weighing := lowered lighter far
  let t ← words m "step_words" mixerHeads (inField "log" (pieceFields logStep.knots) ++ doublingFields decaying) (hashed := false)
  let decay ← doubling t decaying ((← curve (t.part "log") logStep argument) + rate)
  let weight ← doubling (← words m "weight_words" mixerHeads (doublingFields weighing) (hashed := false)) weighing
    (decay.argument - rate + height - (depth s).from 4)
  let (jump, own) ← pieces (s.part "jump") jumps
  let (_, [same, moved, lost]) ← pieces (s.part "coming") (below 3) | throw "jump"
  for (a, b) in [(s "forced", own.head!), (jump - s "forced", (s "slack").top),
    (1 - same, s "kept_total" + s "kept_age" + s "kept_length"),
    (same, s "lost_total" + s "lost_length"), (1 - moved, s "moved_age"), (1 - lost, s "lost_age")] do s.grid.zeroProduct a b
  let age := s "kept_age" + s "moved_age" + s "lost_age"; let length := s "kept_length" + s "lost_length"
  -- A total is laid with 2 ^ 36 added, so that its top bit says whether the bucket is full. A weight is the step of the total.
  let total (cut : ℕ) := (s "kept_total").from cut + (s "lost_total").from cut - 2 ^ (36 - cut)
  let carried (cut : ℕ) := (s "kept_total").from cut - 2 ^ (36 - cut) * same + (s "lost_total").from (cut + 8) -
    2 ^ (28 - cut) * (1 - same)
  -- A number, what the token before says that it is, what it is at first, and its bits. One or two constraints hold them.
  let laws : List (Tensor × Tensor × Tensor × ℕ) := [(total 0, carried 0, 0, 40), (age, s "kept_age" + same, 0, positionBits + 1),
    (length, s "kept_length" + s "moved_age" + moved, 0, positionBits + 1), (s "jump_marker", s "coming_marker", 2, 2),
    (s "forced", (s "kept_total").top + (s "lost_total").top, 0, 1), (s "slack", 0, 0, 2),
    (depth s - 2 ^ 29 * jump, depth s, -2 ^ 29, 0)]
  let units : List ℤ := ((laws.map (·.2.2.2 + 1)).scanl (· + ·) 0).map (2 ^ ·)
  let (added, rest) := weight.lower lighter far; let (lost, mean) := decay.lower fading far
  let rest := -(rest + units[5]! * weight.byOctave fun (octave, _) => if octave < 10 then 1 else 0) - units[5]! * high
  for (laws, products, forms) in if far then [(laws.dropLast, -added, rest), (laws.drop 6, lost, mean)]
      else [(laws, -added + units[6]! * lost, rest)] do
    s.rule (products + weighed units (laws.map (·.1)) + forms - previous (weighed units (laws.map (·.2.1))) -
      weighed units (laws.map (·.2.2.1)) * back.opening)
  let step (cut : ℕ) := total (cut - finer) - previous (carried (cut - finer))
  pure (step 17, step 25, (← back.number) - age - (← counting [edge]) * length)
/-- One-hots of the edges' digits. A one past a chunk's spans counts twice. -/
def marks (edges : Tensor) : R (List Tensor) := do
  let t ← words m "marks" (mixerHeads ++ [edge, mark]) (edgeDigits.map (·.1, 1)) (hashed := false)
  let hots := edgeDigits.map (t ·.1); let apart : List ℤ := hots.mapIdx fun i _ => 64 ^ i
  let past : Tensor ← if far then do pure (64 * t "upper" * (← marking [mark] (M.spans ≤ 32 * ·))) else pure 0
  t.rule ((weighed apart hots + past).summed [mark] - apart.sum)
  t.rule (((← counting [mark]) * weighed (edgeDigits.map (·.2.1)) hots).summed [mark] - edges); pure hots
end Readable.Menu.Hybrid
