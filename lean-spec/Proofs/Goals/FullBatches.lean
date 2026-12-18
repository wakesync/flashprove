-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Provider
import Proofs.Earlier.HonestService
import Proofs.Earlier.VerifierDescription
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.fullBatchesAdmitted : Prop :=
  ∀ (verifierDescription : ParsedVerifierDescription)
    (i : Fin (verifierDescription.last + 1)),
    let B :=
      batchShapeOf (verifierDescription.contents i).schedules
        (verifierDescription.sharedSlots i)
    0 < B.usableSlots ∧
    (B.usableSlots ≠ B.slots ↔
      (verifierDescription.settings i).isSome ∧ B.classifier.isSome) ∧
    B.question ≠ 0 ∧
    (B.track ≠ 1 →
      ¬ ((verifierDescription.contents i).layout.lineup matches
        .every .. | .far .. | .menu ⟨.far ..⟩ _) ∧
      32 ≤ B.track ∧ 8 * B.track ∣ B.slots) ∧
    (∀ j < B.track, B.earliest j =
      if j < 32 ∨ 64 < B.track then 0 else if j < 48 then 24 else 32) ∧
    ∃ p : BatchLayout B, ∀ requests : List ClientRequest,
      requests.length ≤ B.usableSlots →
      (∀ k, ∀ r ∈ requests[k]?, if B.track ∣ k
        then (verifierDescription.parameters i).WellFormed (0 :: r.prompt)
          r.output
        else r.output = []) →
      p.Admits requests

end Statements
