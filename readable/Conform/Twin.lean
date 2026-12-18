-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The comparison of a same-weights description with the text. -/
import Conform.Run
import Protocol.TwinKey
namespace Readable.Conform
open KL KL.Klv

/-- The twin's texts, with the commitment to the weights from the first key's. -/
def joined (T B : Papers) : Papers := { B with model := T.model, index := { B.index with carried := [], spare := 0 } }
variable [Circuits] (done : Job → Bool) (files : ℕ → ByteArray) (T : Papers) (K : Readable.Key)
def twinBatch (A : Ahead) : Bool :=
  let side second := Side.described A (cardsAt T.cards second) (mask :: T.own) (originIn T.index.made [] T.part T.data)
  single T.moves && (side true).steps = (side false).steps &&
  program done files (side false) (.text K.batch K.batch.brought (K.batch.origin files)) false [0, 2, 3, 9, 10]
    [(1, 1), (8, 8)] [] [] K.batch.circuit
def twinned : Bool :=
  numbers T K && (T.lists = [] ∧ T.classes = 1 ∧ T.terms.question = 0 ∧ T.terms.heats = 0 ∧ T.terms.prompted = none) &&
  (T.pair.ahead false).toOption.any (twinBatch done files T K) &&
  [false, true].all fun guard => [false, true].all fun linking =>
    ((T.pair.side guard).aheadTie linking false).toOption.any (once done files T K guard linking)
omit [Circuits] in
/-- What the program decides, given the texts of the first key and of the twin. -/
def conformTwin (texts texts' : Main.Sources) (a : Author) : Bool :=
  match Main.papers texts, Main.papers texts' with
  | .ok (T, true), .ok (B, true) => let x := inputsOf T (Bridge.laidBy (Main.laidOf texts)).lineup a
    (key x).toOption.any fun K => (twinKey x K.weights B.guard.code.n a.choices).toOption.any
      (twinned (prove ·) (filesIn texts) (joined T B))
  | _, _ => false
end Readable.Conform
