-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of sheets, masks and words. -/
import Prover.Mind
import Direct.Twins.OpenOracles
noncomputable section
open scoped Classical
namespace Readable.Direct.Mind
open KL
variable [Setting]
local notation "c" => Setting.parameters.cards

/-- An array that the cards share takes the next values, or random ones. Each card's area holds its run. -/
def share (area x : SecretV) (masks : Bool) (m : Mind) : Mind :=
  let v : Hid → Values := if masks then fun h l => random false x.key 0 h l[0]! else m.next
  (m.fill area fun h l => v h [area.shape[1]! * l[0]! + l[1]!]).write (fun h l => if InBox l x.shape then v h l else 0) x.key ⊤
/-- Room that was left has zeros. -/
def close (x : SecretV) (m : Mind) : Mind := m.write 0 x.key ⊤
/-- Behind its random coefficients, a row interleaves the cards' runs of entries. -/
def sheetRows (x : SecretV) (code : Readable.Code) (m : Mind) : Mind := (m.close x).say fun h l =>
  let e := l[0]! - code.randomness
  (m.close x).secret x.key h [e % c, code.length / c * l[1]! + e / c]
/-- A row for each card's entries, two uniform rows for each card, and empty rows. -/
def lastRows (x : SecretV) (code : Readable.Code) (m : Mind) : Mind := (m.close x).say fun h l => let e := l[0]!; let row := l[1]!
  if row < c then (m.close x).secret x.key h [row, e - code.randomness] else
  if row < 3 * c then random false (x.key + 1) ((code.randomness + code.length) * row) h e else 0
/-- Array j is operand j, on (card, place, word). A card's row has a run of places of each array, from its first column on. -/
def wordRows (arrays : List ((ℕ × ℕ) × ℕ)) (code : Readable.Code) (rows : ℕ) (m : Mind) : Mind := m.say fun h l =>
  let e := l[0]! - code.randomness; let i := e / c
  ∑ j ∈ Finset.range arrays.length, let ((places, width), first) := arrays[j]!; let run := ceilDiv places rows
    let p := run * l[1]! + (i - first) / width
    if first ≤ i ∧ i < first + run * width ∧ p < places then m.operand j 0 h [e % c, p, (i - first) % width] else 0
/-- Words are read off the rows. -/
def words (x : Oracle.V) (all : List Words) (m : Mind) : Mind := all.foldl (init := m) fun m' w =>
  m'.write (fun h l => m.rows x.word.id h
    [x.code.randomness + c * (w.first + w.width * (l[1]! % w.run) + l[2]!) + l[0]!, l[1]! / w.run]) w.key ⊤
/-- The bits of numbers plus half their range. -/
def bits (numbers : SecretV) (width : ℕ) (x : SecretV) (m : Mind) : Mind := m.fill x fun h l =>
  if (m.of numbers h l.dropLast + 2 ^ (width - 1)).val.testBit l.getLast! then 1 else 0

at_hint "shared" b : Secret × Secret × Bool => share b.1 b.2.1 b.2.2
at_hint "sheet" b : Secret × Readable.Code => sheetRows b.1 b.2
at_hint "last sheet" b : Secret × Readable.Code => lastRows b.1 b.2
at_hint "rows of words" b : List ((ℕ × ℕ) × ℕ) × Readable.Code × ℕ => wordRows b.1 b.2.1 b.2.2
at_hint "words" b : Readable.Oracle × List Words => words b.1 b.2
at_hint "bits" b : Secret × ℕ × Secret => bits b.1 b.2.1 b.2.2
end Readable.Direct.Mind
