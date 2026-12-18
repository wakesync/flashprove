-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Tie.Scales
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Scales are marked private exactly if the constants file has a private entry.** Take public parameters, and a model block of their model class at the model variant that the model class names (`KL.Dsl.Model.filled`). Its field `scales` is `private` if and only if a data file named in its field `constants` has an entry that contains the string `private`. -/
theorem scalesArePrivateAsWritten
    (pp : PublicParameters validityChecker.core) :
    let s := pp.spec
    ∀ family ∈ s.families, let m := s.proves.elim family family.variant
      m.field "scales" = .secret ↔
        ∃ d, .atom (.file d) ∈ (m.field "constants").parts ∧
          ∃ name entries, s.contents.lookup d = some (.node name entries) ∧
            ∃ key x, (key, x) ∈ entries ∧
              .atom (.text "private") ∈ x.parts := by
  with_reducible_and_instances exact @Proved.scalesArePrivateAsWritten pp

end Statements
