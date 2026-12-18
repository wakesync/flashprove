-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The same-weights IOP of the text. The root stands in the place of the safeguard. -/
import Top.Iop
noncomputable section
open scoped Classical
namespace Readable
open Statements

/-- As SameWeightsVerifierDescription.parameters of the statements, without a question: one layout, no index, a track
with one more position, and the client's arrays without number 7. -/
def Key.twinParameters (K : Key) (X : Free) : Statements.Parameters :=
  let B := { K.shape with positions := K.shape.positions + 1 }
  let number i := let place := (K.batch.own.map (·.id)).idxOf i; if 7 ≤ place then place + 1 else place
  { K.parameters X with
    BatchLayout := Unit, Admitted _ _ := True, describe _ := (X.batchLabel, []), index := none
    arrays _ string i := K.array [] string (K.batch.origin X.files i)
    clientArrays _ slot prompt output := let r := request prompt output
      if B.WellFormedFor r then some fun i index => B.clientArray K.terms.marked slot r (number i) index else none
    bitsArrays _ _ bits i _ := if i = K.batch.told then bits else 0 }
/-- As SameWeightsVerifierDescription.iop, with the one score 0. -/
def twinIop (Φ : Statements.Parameters) (p : Φ.BatchLayout) : HolographicProtocol :=
  { Weights := Φ.weights.Secret, weights := Φ.weights.encoding
    Safeguard := Φ.safeguard.Secret, safeguard := Φ.safeguard.encoding
    randomString := Φ.randomString, WellFormed _ _ := True, Allows _ _ := True, Admitted _ _ := True
    BatchLayout := Unit, describe _ := Φ.describe p, maxBatchSize _ := Φ.slots, indices := [], indexOf _ := 0
    BatchResult := Statements.Held, onlineBatch _ := Φ.verifier p, maskLength _ := 16 * (Φ.maskShape.map (· + 1)).prod
    acceptsSlot _ second held slot mask prompt output := (∃ c ∈ prompt.head?, c < 1) ∧
      (∀ n ∈ prompt.tail.length :: output.length :: prompt.tail ++ output, n < 2 ^ 32) ∧
      ∃ own ∈ Φ.clientArrays p slot prompt output, Φ.Reads second held own mask
    readBits _ := Φ.readBits p
    nextToken _ _ := none, ValidOutput _ _ _ := True, bits := 0, bitsAt := 0 }
end Readable
