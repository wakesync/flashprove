-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Proofs.Earlier.CatalogDigests
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.labelFixesMaster : Prop :=
  ∀
    {verifierDescription verifierDescription'}
    (E : MasterComparison verifierDescription)
    (E' : MasterComparison verifierDescription'),
    let F := verifierDescription.contents 0
    let F' := verifierDescription'.contents 0
    E.master.label.rtake 64 = writtenHash E.description ∧
    (writtenForm F false = writtenForm F' false →
      Option.map (·.contents) E = Option.map (·.contents) E' →
      E.description = E'.description) ∧
    (E.description = E'.description →
      { E.master with label := E'.master.label } = E'.master ∧
      (E.Full ↔ E'.Full) ∧
      (E.Full →
        longContextSuffix F.layout.lineup = longContextSuffix F'.layout.lineup →
        F.layout.lineup.core = F'.layout.lineup.core ∧
        let reach (x : ParsedVerifierDescription) i := (batchShapeOf
          (x.contents i).schedules (x.sharedSlots i)).reach
        (¬ forManyPositions F.layout.lineup →
          ¬ forManyPositions F'.layout.lineup →
          ∀ i j, reach verifierDescription i =
            reach verifierDescription' j)))

end Statements
