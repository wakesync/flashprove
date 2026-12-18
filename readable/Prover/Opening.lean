-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of an opening. -/
import Prover.Oracle
import Direct.Twins.OpenOracles
noncomputable section
namespace Readable.Direct.Mind
open KL Finset
variable [Setting]
/-- The rows' values under b on (card, row), and the parts that answers leave out on (point, row). -/
def rowValues (x : Opening.V) (m : Mind) : Mind := let o := x.oracle; let rows := m.rows o.word.id
  x.rest.elim id (fun a m => m.fill a fun h l => evalF (rows h [·, l[1]!]) o.code.padStart (o.points [l[0]!])) <|
    m.fill x.values fun h l => x.b fun i => rows h [o.code.randomness + Setting.parameters.cards * i + l[0]!, l[1]!]
/-- The part of the weights on entries (n = 0) and squares (n = 1) that the verifier doesn't know, on (card, i). -/
def maskedWeights (m : Mind) (n : ℕ) : Hid → Values := m.get "masked weights" n
/-- The entries v on (card, row, column), and all weights on them. -/
def _root_.Readable.Direct.sheetOperand (y : SheetState.V) (weights : List ArrV) (v : Values) (H : ℕ → Values) (n i : ℕ) :
    Values := fun l =>
  let place := [l[0]!, y.columns * l[1]! + l[2]!]; if i = 0 then v place else weights[n]! l + H n place
def sheetOperands (y : SheetState.V) (weights : List ArrV) (m : Mind) : Mind := m.push fun n i h =>
  sheetOperand y weights (m.secret y.all.key h) (if y.maskedWeights = 0 then 0 else (m.maskedWeights · h)) n i
/-- The places on (card, row, place in the row), under the weights on their words. -/
def _root_.Readable.Direct.wordOperand (terms : List (Words × WordTerm.V)) (μ : Meanings) (n : ℕ) : Values := fun l =>
  terms[n]?.elim 0 fun q => ∑ j ∈ range q.1.width, q.2.onWord [j] * μ q.1.key [l[0]!, q.1.run * l[1]! + l[2]!, j]
def wordOperands (terms : List (Words × WordTerm.V)) (m : Mind) : Mind := m.push fun n _ h => wordOperand terms (m.meanings h) n
at_hint "row values" b : Opening => rowValues b
at_hint "sheet operands" b : SheetState × List Arr => sheetOperands b.1 b.2
at_hint "word operands" b : List (Words × WordTerm) => wordOperands b
at_hint "gather" b : List ℕ => (gather · b)
end Readable.Direct.Mind
