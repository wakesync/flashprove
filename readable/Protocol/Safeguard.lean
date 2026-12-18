-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The safeguards: a probe, a question behind the text, a count of caps and clamps, and patterns (spec/ENDS.md, section 6). -/
import Protocol.Classifier.Repeated
namespace Readable.Model
open List
variable [M : Outline] [Q : Seating]

/-- The tokens' axes with further ones, and the lanes last. -/
def tokensWith (more : Axes) : Axes := tokens.dropLast ++ more ++ [pos]
/-- A hashed table with the bits of some tensors, which so are numbers of these widths. -/
def lay (name : String) (axes : Axes) (fields : List (String × Tensor × ℕ)) : R Grid := do
  let t ← table s!"safeguard/{name}" [] axes.tail.dropLast [] [] axes.getLast! (fields.map fun x => (x.1, x.2.2)) (hashed := true)
  for (field, a, _) in fields do rule (t field - a)
  pure t
def layNumber (name : String) (a : Tensor) (bits : ℕ) (more : Axes := []) : R Tensor :=
  return (← lay name (tokensWith more) [("value", a, bits)]) "value"
/-- 1 where a ≥ 0, for |a| < 2 ^ bits. -/
def isNotNegative (name : String) (a : Tensor) (bits : ℕ) (more : Axes := []) : R Tensor :=
  return (← layNumber name (a + 2 ^ bits) (bits + 1) more).plane bits
/-- A hashed table of one bit for each token and index. -/
def marks (name : String) (slots : Axes) (more : Axes := []) : R Grid :=
  table name [] (slot :: M.spanAxes ++ more) [] slots pos [("on", 1)] (hashed := true)
/-- A token a row, as a number and as a product of one-hot digits. -/
def oneHot (name : String) (V : Axes) : R (Tensor × Tensor) := do
  let (parts, hots) := (← [(0, 1), (1, 2), (2, 4), (4, 5)].mapIdxM fun i (first, last) => do
    let digit := V.extract first last; let hot := (← marks s!"{name}{i}" digit) "on"
    require (1 < volume digit) "a digit without a choice"; rule (hot.summed digit - 1)
    pure (volume (V.drop last) * ((← counting digit) * hot).summed digit, hot)).unzip
  pure (added parts, hots.foldl (· * ·) 1)
/-- Each token's line of the weights. -/
def lines (name : String) (hot : Tensor) (w : Atom) : R Atom :=
  let hot := hot.rename (embeddingLines.take 1) ((w.axes.take 1).filter (·.isCard))
  store name ((hot * w).summed (w.axes.take 5)) (w.sized.drop 5)

/-- Marks on rows (the question's last, text or question, judged, a piece's), the question's tokens, the tokens that are
fed, the hashed words of the probe's lines, and for prompt and reply the count of each pattern's matches. -/
structure Marked where
  (closing live judged piece asked token hot words : Tensor)
  found : List Tensor
  fromLater : Option (Tensor → Tensor)
/-- The question follows the text: a row's step is 0 in the text, then 1, 2 and so on, and its token is the question's.
The patterns' automata run over the prompt, and again from state 0 over the reply. A step has the next state, a bit for a match,
and the sign for a match at the end of the text. This page covers one probe, read at the question's last row. -/
def markRows : R Marked := do
  let q := M.terms.question; let step := axis "step" (q + 2); let next := axis "step_rule" q
  let test := { clear := M.terms.test.clear, patterns := pattern.size }
  require (0 < q * pattern.size ∧
    M.terms.toManner = ⟨q, true, 0, 0, 0, true, true, M.terms.clamps, M.terms.prompted, test, M.terms.start⟩) "safeguards"
  -- A word is two signed bytes, so it is at least -128 x 257. Of the marks below, nothing reads that of step q + 1.
  let words ← lay "words" (card :: guardLines.tail ++ probe :: channels)
    [("value", (← weight "safeguard/words" : Tensor).rename (guardLines.take 1) [card] + 128 * 257, 16)]
  let steps ← marks "safeguard/marks" [step]; let on := steps "on"
  let now := ((← marking [next, step] fun i => i = 0 ∨ i % (q + 2) = i / (q + 2) + 1) * on).summed [step]
  let before := ((← marking [next, step] fun i => i % (q + 2) = i / (q + 2)) * on).summed [step]
  rule (now - (← back before 1) - byPosition (← marking position (· = 0)) * (← marking [next] (· = 0)))
  let inText := on.fix [step] 0; let opening := on.fix [step] 1; let closing := on.fix [step] q
  let asked := ((← marking [step] fun i => 0 < i ∧ i ≤ q) * (← committedNumbers step 1) * on).summed [step]
  let (token, hot) ← oneHot "token" embeddingLines
  hashLast [words, steps]
  -- Axes of size 1 and factors 1, here and below, only match the planner.
  let run := axis "pattern_run" 1; let kind := axis "is_judged" 2
  let states := (← marks "safeguard/states" [state] [run, pattern]) "on"
  let flags := (← marks "safeguard/judged" [kind]) "on"; let judged := flags.fix [kind] 1
  if M.terms.shut ≠ 0 then rule (byPosition (← marking position (· = M.terms.shut)) * (closing + judged))
  let fromLater ← M.terms.prompted.mapM (repeated · token closing)
  let reply ← back judged 1
  let begins ← layNumber "anew" (reply - (← back judged 2) + opening) 1
  let automata ← lines "safeguard/steps" hot (← weight "safeguard/steps")
  let after ← layNumber "after" ((states * automata).summed [state] + 128) 8 [run, pattern]
  rule (states.summed [state] - 1)
  rule (((← counting [state]) * states).summed [state] - (1 - begins * (← numbers [run] [1])) * (← back (after.slice 0 6) 1))
  let found ← [(inText - reply, begins), (reply, opening)].mapM fun (along, behind) => do
    let ended := (← back (1 - after.plane 7) 1).fix [run] 0
    pure ((← Q.total (along * (after.plane 6).fix [run] 0)) + (← Q.total (behind * ended)))
  pure ⟨closing, ((← marking [step] (· ≤ q)) * on).summed [step], judged, flags.fix [kind] 0, asked, token, hot,
    words "value" - 128 * 257, found, fromLater⟩

def levelBits : ℕ := 31 + log2 (volume channels * (layers + 1))
/-- Adds line i of the probe, on a norm's output, to the level, and counts the caps that acted. -/
def probed (i : ℕ) (x : Atom) (capped : Tensor) (before : Option Grid) : R Grid := do
  let share := (x * (← weight "safeguard/words" : Tensor).fix guardLines i).summed (x.axes.diff tokens)
  lay s!"sums{i}" (tokensWith [probe]) [("level", before.elim ((2 : Tensor) ^ levelBits) (· "level") + share, levelBits + 1),
    ("caps", before.elim 0 (· "caps") + capped, 7 + log2 (layers + 1))]
/-- By token, a sum of squares that is 0 just if none of the table's clamps halves a number (ENDS.md, "Clamps").
The counts of unusual planes, which have the clamp's sign, are the digits of numbers under 2 ^ 47. -/
def halvings (t : Grid) (planes : List Tensor) : R Tensor := do
  let base := planes.length + 1
  let digits := ((t.place ++ t.slots).diff (piece :: tokens)).foldr (init := []) fun x ds =>
    if base ^ (volume ds * x.size) < 2 ^ 47 then ds ++ [x] else ds
  let powers ← numbers digits ((range (volume digits)).map (base ^ ·))
  let a : Tensor ← stored s!"{t.table.name}/halved" ((powers * added planes).summed digits)
  let squares := (a * a).summed (a.axes.diff (piece :: tokens))
  pure (if piece ∈ t.place then (squares.rename [card, piece] [cardAxis "from", card]).summed [cardAxis "from"] else squares)
/-- A hashed word of 116 bits adds up those of the tables that close, and the word before. -/
def countClamps (number : ℕ) (closing : List Grid) (before : Option Grid) : R (Option Grid) := do
  let clamps := (← get).clamps; let found := closing.filterMap fun t => (clamps.lookup t.table.id).map (t, ·)
  if found.isEmpty then return none
  modify fun s => { s with clamps := s.clamps.filter (·.1 ∉ closing.map (·.table.id)) }
  let all := (added (← found.mapM fun (t, planes) => halvings t planes)).named "limits" tokens
  lay s!"limits{number}" tokens [("value", all + before.elim 0 (· "value"), 116)]

def bit := axis "verdict_bit" (M.terms.bits + M.terms.prompted.isSome.toNat)
/-- The last bit is always shown. -/
def shown : List ℕ := (range (bit.size - 1)).diff M.unshown ++ [bit.size - 1]
/-- Committed numbers have 80 bits. -/
def wide : ℕ := max 80 levelBits + 1
/-- 1 where the next token wins a tie with the all-clear token. -/
def earlier (next : Tensor) : R Tensor := isNotNegative "earlier" (M.terms.test.clear - 1 - next) (log2 (volume embeddingLines))
/-- Returns the mark of a clear answer, and for each bit of the verdict a number that is negative if the bit is 0. They tell of
the probe behind the question, an answer other than the all-clear token, caps, the patterns, the classifier, and a piece of a
longer text. -/
def findings (X : Marked) (next hit beaten caps : Tensor) : R (Tensor × Tensor) := do
  let allClear := X.closing * (1 - beaten)
  rule (allClear * (next - M.terms.test.clear))
  discard (lay "named" tokens [("room", M.terms.vocabulary - 1 - next, log2 M.terms.vocabulary)])
  let any (i : ℕ) (a : Tensor) : R Tensor := return (← marking [bit] (· = i)) * ((← Q.total a) - 1)
  let hits := (← Q.total (X.closing * hit)) - (← committedNumbers probe 1)
  let found ← X.found.mapIdxM fun i a =>
    return ((← mapOf [pattern] [bit] (range' (3 + i) pattern.size 2)) * (a - 1)).summed [pattern]
  let cleared : List Tensor ← X.fromLater.toList.mapM fun (f : Tensor → Tensor) =>
    return (← marking [bit] (· = bit.size - 2)) * f (← Q.total allClear)
  pure (allClear, ((← mapOf [probe] [bit] [0]) * (← numbers [probe] [1]) * hits).summed [probe] + (← any 1 (X.closing * beaten)) +
    (← any 2 (X.live * caps)) + added found - added cleared + (← any (bit.size - 1) X.piece))
/-- The shown bits as one number for each request. -/
def spellBits (excess : Tensor) (wide : ℕ) : R Tensor := do
  let bits ← isNotNegative "verdict" excess (wide + log2 (volume Q.rows) + 1) [bit]
  let number := ((← numbers [bit] ((range bit.size).map fun i => if i ∈ shown then 2 ^ shown.idxOf i else 0)) * bits).summed [bit]
  let told : Tensor ← if M.terms.prompted.isSome then do pure ((← marking [slot] (· < clientSlots)) * number) else pure number
  pure (Q.telling * told.fix (position.diff Q.apart) 0)
/-- Clamps count beside the caps, but not on a fixed first token. -/
def verdict (X : Marked) (excess : Tensor) (clamps : Grid) : R Tensor := do
  require (← get).clamps.isEmpty "clamps aren't counted"
  let acted := (← Q.pastStart) * (← isNotNegative "acted" (clamps "value" - 1) 116)
  spellBits (excess + (← marking [bit] (· = 2)) * (← Q.total (X.live * acted))) wide
end Readable.Model
