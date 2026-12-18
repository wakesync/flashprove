-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The safeguards and the head on exact sums (spec/ENDS.md). A logit is its sum, rounded up to 2 ^ -10. -/
import Protocol.Floats.Layer
import Protocol.Head
namespace Readable.Bfloat
open List hiding span
open KL.Bf16 (marginEntry)
open Model hiding probed report judge
variable [M : Bfloat] [Seating] (Y : Model.Marked) (n : Normed)

/-- Adds line i of the probe, on a norm's output, to the level. -/
def probed (i : ℕ) (before : Option Grid) (wait := 1) : X Grid := do
  let t ← wordTable s!"safeguard/sums{i}" 20 [probe]; let line := guardLines[1]!
  exact ((← signedIn t (-416)) - (← before.elim (pure 0) (signedIn · (-416))) -
    (n.tensor * (Y.words.fix [card] (i / line.size)).fix [line] (i % line.size)).summed channels)
  closeAfter wait { tables := before.toList }; pure t
/-- The words of a signed number, of which the last has the sign. -/
def limbs (t : Grid) : X Tensor :=
  return ((← numbers t.lanes ((range 32).map (2 ^ ·))) * t "on").summed t.lanes -
    2 ^ 31 * (← placed t.slots (volume t.slots - 1) [1])
/-- From limbs of 32 bits that may be negative or too large, a number of 100 bits with the sign of their sum: each limb takes
the carry of the one below. -/
def carried (name : String) (a : Tensor) (limb : Axes) (more : Axes := []) : X Tensor := do
  let lower := [axis "lower" (volume limb)]
  let total := (← table s!"safeguard/{name}" [] (slot :: span :: more ++ limb) [] [] pos [("sum", 100)] (hashed := true)) "sum"
  let below : Tensor ← marking (limb ++ lower) fun i => i / volume limb = i % volume limb + 1
  rule (total - 2 ^ 99 - a - (below * (total.from 32 - 2 ^ 67).rename limb lower).summed lower)
  pure ((total - 2 ^ 99).fix limb (volume limb - 1))
/-- Of one token a row, with 17 words under the logit's unit. A token that the model lacks loses 2 ^ 272. -/
def logit (name : String) (line unused : Tensor) : X Grid := do
  let t ← wordTable name 28
  exact ((n.tensor * line).summed channels - two 272 * unused + two (-10) - two (-554) - (← signedIn t (-554))); pure t
/-- Returns the mark of a clear answer, and the verdict. The threshold counts 2 ^ -32. -/
def report (sums chosen clear : Grid) (next : Tensor) : X (Tensor × Tensor) := do
  let level := (← back (← limbs sums) 0) - (← committedNumbers probe 0) * (← placed sums.slots 12 [1])
  let hit ← isNotNegative "hits" (← carried "windows" level sums.slots [probe]) 100 [probe]
  let unit ← placed clear.slots 17 [1]
  let lead := (← placed clear.slots 17 (replicate 11 1)) * ((← limbs chosen) - (← limbs clear)) - unit + unit * (← earlier next)
  let (allClear, excess) ← findings Y next hit (← isNotNegative "answer" (← carried "lead" lead clear.slots) 100) 0
  pure (allClear, ← spellBits excess 100)
/-- The next tokens with their logits, the mark of a clear answer, and the verdict. -/
def answers (sums : Option Grid) (wait := 1) : X (Tensor × Grid × Tensor × Tensor) := do
  let sums ← probed Y n layers sums wait; let V := embeddingLines; let clear := M.terms.test.clear
  let (next, hot) ← oneHot "next" V; let head ← weight "head/lines"; let unused ← read "head" "unused"
  let chosen ← logit n "chosen" (← lines "own_line" hot head) ((hot * unused).summed V)
  let other ← logit n "clear" (.fix head V clear) (unused.fix V clear)
  hashLast [sums]
  pure (next, chosen, ← report Y sums chosen other next)
/-- No token's logit and noise pass the row's ceiling. Where a row counts at its gap, that is the next token's logit and noise
plus the gap. Returns the margins, the ceilings, and the lead of each token's noise over the next token's. -/
def margins (chosen : Grid) (allClear : Tensor) (rows : Axes) (picked : Tensor → Tensor) (s noise : Grid) :
    X (Grid × Grid × Tensor) := do
  let V := embeddingLines; let used := 1 - (← read "head" "unused"); let values : Tensor ← stored "noise" (noise "value")
  hashLast [s]
  let ceiling ← wordTable "ceiling" 12 (rows := rows)
  exact ((s "close" + picked allClear) *
    ((← signedIn ceiling (-10)) - picked (← signedIn chosen (-554) 17) - (s "noise" + s "near") * two (-10)))
  let [margin] ← siteTable "margins" [marginEntry] V (rows := rows) | throw "margins"
  margin.equals (used * (← signedIn ceiling (-10)) - used * values * two (-10) -
    picked ((n.tensor * (← read "head" "lines")).summed channels))
  pure (margin.table, ceiling, values - s "noise")
/-- One turn of the head, on a few slots. Returns the margins, the hashed tables that they read, and what the clients check. -/
def judge (chosen : Grid) (next allClear : Tensor) (first : ℕ) (few : Axis) : X (Grid × List Grid × List Output) := do
  let V := embeddingLines; let picked ← picking first few; let s ← scoreTable few 0 0; let noise ← noiseTable V few
  let (margin, ceiling, lead) ← margins n chosen allClear (few :: position) picked s noise
  pure (margin, [noise, s, ceiling], ← scores Y V first few s picked next allClear lead)
end Readable.Bfloat
