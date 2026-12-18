-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The last oracles (ePrint 2026/391, Construction 7.2; spec/PROTOCOL.md, section 4). -/
import Protocol.Opening
namespace Readable
open KL List

/-- Each card has one row M, two uniform rows g beside it and, if leaves have no salts, empty rows that are never shown. -/
def Sheet.commitLast (s : Sheet) : O Unit := do
  let [bits, t] ← choice "last" | throw "last code"
  require (bits ≤ 32 ∧ t ≤ 1024) "last code"
  let p ← parameters; let randomness := roundUp (t + 4) 4
  let x ← s.state; let code := { n := 2 ^ bits, t, randomness, padStart := randomness - 2, length := x.size }
  let rows := p.cards * (3 + if p.salted then 0 else ceilDiv 3 p.cards)
  require (x.oracle.rows = 0 ∧ (randomness + x.size) * rows < 2 ^ 64) "last sheet"; hint "last sheet" (x.all, code)
  let (word, points) ← commitWord "last" code rows (uniform := (p.cards, 3 * p.cards))
  let answers ← sendSealed "answers" [2, rows] (.answers word points)
  s.change ({ · with oracle := { code, rows, word, points, answers := default }, answers, last := true }); s.settle
/-- Commits the sheet of values, which may also take masks; then the second and third step of an opening. -/
def endOpening (values : Sheet) (masks := 0) (last := false) : O Unit := do
  if masks > 0 then values.addPool masks
  if last then values.commitLast else if (← values.state).size > 0 then values.commit
  let folds ← newSheet "folds"
  addFolds folds
  if (← folds.state).size > 0 then folds.commit
  openFolded
/-- All three steps at once. -/
def flush (wordsOnly := false) (masks := 0) (last := false) : O Sheet := do
  let values ← newSheet "values"
  reducePlain values wordsOnly
  endOpening values masks last; pure values

/-- The claim now reads: the inner product of W and M, plus a public number, is 0. The prover sends the products of W with both g,
and after coins e the rows v = g + e M. These must fit the claim, and the oracles at random positions and the outside points.
This is checked entry by entry, which is stricter than under weights. -/
def conclude (last : List Sheet) : O Unit := do
  let c ← cards; let W ← last.mapM (·.weights); let oracles ← last.mapM fun s => return (← s.state).oracle
  require ((← last.mapM (·.state)).all (·.last) ∧ (last.map (·.number)).Nodup) "last oracles"
  let known ← absorb
  noTermsLeft
  hint "masked totals" (oracles, W)
  let masked ← sendSealed "masked totals" [2] .solved
  let e ← coins 2 (risk := degreeRisk 1 + (oracles.map fun o => c * errMix prime 1 o.code.decoded).sum)
  let shown ← oracles.mapM fun o => do hint "shown rows" (o, e); send "shown rows" [c, 2, o.code.randomness + o.code.length]
  let columns ← openSealed oracles
  let totals ← define "total" <| arr f < 2; e f * known [] + total ((oracles.zip (W.zip shown)).map fun (o, W, v) =>
    sum card < c, i < o.code.length; W [card, i] * v [card, f, o.code.randomness + i])
  let masked ← masked.reveal
  check (arr f < 2; totals [f] - masked [f])
  for (s, o, v, M, values) in last.zip (oracles.zip (shown.zip columns)) do
    let ⟨n, t, randomness, padStart, length, _⟩ := o.code
    discard (coins t (risk := 0)); discard (coins 2 (risk := 0)) -- They only serve a verifier that batches these checks.
    let gap (a : Leaf) (first : ℕ) (power : Ix → Ix → Ex) := arr q < a.shape[0]!, f < 2, card < c;
      (sum i < randomness + length - first; power (first + i) q * v [card, f, first + i]) -
        a [q, c * (1 + f) + card] - e f * a [q, card]
    check (gap (← values.reveal) 0 fun i q => sum y < n; M [q, y] * domain.power i [y])
    check (gap (← (← s.state).answers.reveal) padStart fun i z => o.points.power i [z])

/-- Folds what is open until it is small, and shows it under masks. -/
def openAll : O Unit := do
  require (!(← get).ending) "ended"; modify ({ · with ending := true })
  let mut last := []
  if (← get).pool.isNone then let s ← newSheet "masks"; s.addPool 512; s.commitLast; last := [s]
  else last := [← flush (masks := 512) (last := true)]
  for _ in range 16 do
    let s ← get
    let length := (s.openSheets.map fun x => let code := s.sheets[x.number]!.oracle.code; code.randomness + code.length).sum
    if s.openWords.isEmpty ∧ s.bounded.isEmpty ∧ s.stack.all (·.blocks.isEmpty) ∧ length ≤ (← parameters).lastLength then break
    discard flush
  let values ← newSheet "values"; let folds ← newSheet "folds"
  reducePlain values; values.commitLast
  addFolds folds; folds.commitLast
  openFolded
  require (← get).empty "an oracle is never opened"
  conclude (last ++ [values, folds])
end Readable
