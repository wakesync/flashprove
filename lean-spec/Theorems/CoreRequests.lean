-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Pair.Requests
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Non-vacuity: valid requests exist for each length variant and permitted score, and invalid ones at sum level 0.** Separated parameters for a prover (`SeparatedProverParameters`) are non-vacuous (`SeparatedParameters.HasSecrets`), and the model class has exactly one decoding rule (`SpecOnTensors.MeetsScore`). -/
theorem requestsExistAtEachLength
    (pp : SeparatedProverParameters validityChecker.core translator.core) :
    pp.toSeparatedParameters.HasSecrets ∧ ∃! D, pp.onTensors.IsRule D := by
  with_reducible_and_instances exact @Proved.requestsExistAtEachLength _ pp

end Statements
