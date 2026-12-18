-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch (spec/PROTOCOL.md, section 11). -/
import Protocol.Layer
import Protocol.Head
namespace Readable.Model
open List
variable [M : Model] [Q : Seating]

/-- A stage: the tables that close, the constraints that are batched in, the tables under root A, the oracles that are opened,
and the private outputs, which follow root A. Tables that outlast many stages get a binary root ahead of the stage. -/
structure Planned where
  (closing : List Ruled) (due : List Tensor) (hashed lasting : List Table) (opened : List ℕ) (outputs : List Output)
structure Timetable where
  (stages : List Planned := []) (clamps : Option Grid := none)
  /-- What the next stages close, and the tables of the root ahead of the next one. -/
  (waiting : List Closing := []) (lasting : List Table := [])
def Timetable.stage (T : Timetable) (more : List Closing) (outputs : List Output := []) : R Timetable := do
  let waiting := beside T.waiting more; let now := waiting.head!
  let clamps ← countClamps T.stages.length now.tables T.clamps
  let opened ← spend now.weights
  let hashed ← takeUnhashed
  let (closing, due) ← take (now.tables ++ if clamps.isSome then T.clamps.toList else []) opened
  pure ⟨T.stages ++ [⟨closing, due, hashed, T.lasting, opened, outputs⟩], clamps <|> T.clamps, waiting.tail, []⟩

/-- **The function**, in stages: one for each layer, one more, one for each turn of the head, which takes at most so many slots,
and a last one for all that is left. -/
def schedule (attend : ℕ → String → Layer → Stream → R Attended) (atOnce : ℕ) : R (List Planned) := do
  require (dims.used = dims.tokens ∧ M.terms.vocabulary = dims.tokens ∧ M.terms.rows = volume Q.rows ∧ M.terms.clamps) "the terms"
  require (evenlyCut ∧ M.settings.layers.all supported) "sizes"
  let X ← markRows; let lasting ← takeUnhashed
  let embedding ← weight "embedding/lines"; let head ← weight "head/lines"
  let mut stream ← outerNorm "start" (← lines "embedded" X.hot embedding) M.settings.start
  let mut sums ← probed 0 stream.x 0 none
  let mut T : Timetable := { waiting := [{ tables := [stream.rest] }, { weights := [embedding] }], lasting }
  for (L, i) in M.settings.layers.zipIdx do
    let A ← attend i s!"layer{i}" L stream
    T := { T with waiting := beside T.waiting A.closings
                  lasting := T.lasting ++ (← takeUnhashed (·.table.id ∈ A.apart.map (·.table.id))) }
    for _ in range A.ahead do T ← T.stage []
    let (next, closings) ← layer s!"layer{i}" L stream A
    let more ← probed (i + 1) next.x stream.capped sums
    T ← T.stage (closings.modifyLast (· ++ { tables := [sums] }))
    for x in A.behind do T ← { T with waiting := x :: T.waiting }.stage []
    stream := next; sums := more
  T ← T.stage []
  require (M.settings.width ≤ 24 ∧ 512 ∣ dims.lines ∧ largestDivisor (dims.lines / 256) 20 ≠ 16) "the lines of the head"
  let (next, hot) ← oneHot "next" headLines
  let chosen := headSums stream (← lines "own_line" hot head); let logit := headSums stream head; let low := M.settings.unit - 10
  let (allClear, excess) ← report X headLines low next chosen logit sums
  let real ← marking headLines (· < dims.tokens)
  let mut earlier := []
  for (first, few) in turns atOnce do
    let (margins, hashed, outputs) ← judge X headLines M.settings.width low next chosen logit allClear real first few
    T ← T.stage [{ tables := margins :: earlier }] outputs
    earlier := hashed
  let bits ← verdict X excess T.clamps.get!
  let left : Closing := ⟨(← get).tables.map (·.toGrid), (← get).weights⟩
  T ← { T with waiting := [] }.stage [left] [⟨"reveal", 0, slot, [], [("verdict", 0, bits)]⟩]
  require ((← get).rules.isEmpty ∧ (← get).tables.isEmpty) "a constraint is never batched in"
  for x in T.stages do for t in x.closing do t.fields.forM (underPrime ·.2.2)
  pure T.stages
end Readable.Model
