-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The head and the score (spec/ENDS.md, section 4). -/
import Protocol.Safeguard
namespace Readable.Model
open List

/-- **A private output** for the requests in the slots from first on. Each tensor must be the holder's own array of that name,
which lies on so many of the groups of axes. One on none is a total over the rows. The array holder marks the request. -/
structure Output where
  (holder : String) (first : ℕ) (slots : Axis) (groups : List Axes)
  parts : List (String × ℕ × Tensor)

/-- 1 where the index on these axes is less than n. -/
def under : Axes → ℕ → R Tensor
  | [], _ => pure 0
  | x :: rest, n => do
    let lower : Tensor ← marking [x] (· < n / volume rest)
    let less ← rest.foldlM (fun (a : Tensor) y => return a * (← marking [y] fun _ => true)) lower
    if rest = [] then return less
    pure (less + (← marking [x] (· = n / volume rest)) * (← under rest (n % volume rest)))
variable [M : Outline] [Q : Seating] (X : Marked) (V : Axes)
/-- 2.75 nats and half a nat, in units of 2 ^ -10. -/
def gapClip := 2816
def halfNat := 512
/-- A judged row is close (rest = 0, near ≤ gapClip, or under halfNat if it is marked as the end) or far (near = gapClip). -/
def scoreTable (few : Axis) (rest chosen : ℕ) : R Grid := do
  let s ← table "score" [] (few :: M.spanAxes) [] [] pos (hashed := true) [("near", 12), ("room", 12), ("rest", rest),
    ("pad", 12), ("close", 1), ("far", 1), ("end", 1), ("spare", 1), ("noise", 15), ("chosen", chosen)]
  let clipped := s "near" + s "room" + (gapClip + 1 - halfNat) * s "end" - gapClip
  s.zeroProduct clipped clipped
  if rest > 0 then s.zeroProduct (s "close") (s "rest")
  s.zeroProduct (s "far") (s "room" + s "end"); pure s
def noiseTable (few : Axis) : R Grid :=
  table "noise" [] (few :: position ++ V.take 1) (V.extract 1 2) (V.extract 2 4) lane [("value", 15)] (hashed := true)
/-- Takes a tensor to these few slots. -/
def picking (first : ℕ) (few : Axis) : R (Tensor → Tensor) := do
  let pick : Tensor ← mapOf [few] [slot] (range' first few.size); pure fun a => (pick * a).summed [slot]
/-- What the clients check: the score (G, the total of clipped gaps, and K, the count of far rows), their rows, and D, the lead
of each token's noise over the next token's. A clear answer has gap 0, and D = 1 at the tokens ahead of it, as a greedy one has.
That is taken off, since the client has D = 0 on this row. A classifier's slots have no client, so a constraint makes it 0. -/
def scores (first : ℕ) (few : Axis) (s : Grid) (picked : Tensor → Tensor) (next allClear lead : Tensor) : R (List Output) := do
  rule (picked allClear * (s "near" + s "rest"))
  rule (picked X.judged - (s "close" + s "far"))
  let lead := lead - picked allClear * (← under V M.terms.test.clear)
  if clientSlots ≤ first then rule ((← picking first few) X.closing * lead); return []
  pure [⟨"number", first, few, [Q.rows, V], [("G", 0, s "near" + s "pad"), ("K", 0, s "far" + s "spare"),
    ("token", 1, picked (X.token - X.asked)), ("next", 1, picked (next - X.closing * next)), ("judged", 1, s "close" + s "far"),
    ("end", 1, s "end"), ("D", 2, lead), ("closing", 1, picked (X.closing + 2 * X.piece))]⟩]
/-- The head takes the slots in even turns, as first slot and axis. The first turn may have fewer. -/
def turns (most : ℕ) (fewer := 0) : List (ℕ × Axis) :=
  let n := clientSlots + fewer; let count := ceilDiv n most
  (range (M.slots / clientSlots)).flatMap fun half => (range count).map fun i =>
    let first := n * i / count - fewer; let few := n * (i + 1) / count - fewer - first
    (clientSlots * half + first, axis s!"head_slot{few}" few)

/-! ## Logits of width bits on the axes V, which count without their low bits -/
variable (width low : ℕ) (next chosen logit : Tensor)
/-- The safeguards' findings, from the probe's level and the logits. -/
def report (sums : Grid) : R (Tensor × Tensor) := do
  let hit ← isNotNegative "hits" ((← back (sums "level" - 2 ^ levelBits) 0) - (← committedNumbers probe 0)) wide [probe]
  let own := (← layNumber "clear" (logit.fix V M.terms.test.clear + 2 ^ 95) 96).from low
  let beaten ← isNotNegative "answer" (chosen + 2 ^ 95 - (own + 1).scaled (2 ^ low) + 2 ^ low * (← earlier next)) 96
  findings X next hit beaten ((sums "caps").fix [probe] 0)
/-- One turn of the head. The margins show that no real token's logit and noise pass the next token's by more than near + rest.
margin = 2 ^ low x (chosen / 2 ^ low + near + rest - D + 1) - 1 - logit. (- 128 + 128 only matches the planner.)
Returns the margins, the hashed tables that they read, and what the clients check. -/
def judge (allClear real : Tensor) (first : ℕ) (few : Axis) : R (Grid × List Grid × List Output) := do
  let picked ← picking first few
  let s ← scoreTable few (width - low) (width + 1)
  rule (s "chosen" - 2 ^ width - picked chosen)
  let noise ← noiseTable V few
  let margins ← table "margins" [] (few :: position ++ V.take 1) (V.extract 1 3) (V.extract 3 4) lane [("value", width)]
  hashLast [s]
  let ceiling := 2 ^ low * ((s "chosen").from low - 2 ^ (width - low) + s "noise" + s "near" + s "rest" + 1) - 1
  margins.rule (real * ceiling - picked logit - margins "value" - ((noise "value" - 128).scaled (2 ^ low) + 2 ^ low * 128))
  let lead := (← stored "noise" (noise "value")) - real * s "noise"
  pure (margins, [noise, s], ← scores X V first few s picked next allClear lead)
end Readable.Model
