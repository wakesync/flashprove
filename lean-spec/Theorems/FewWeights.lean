-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Extra.FewWeights
set_option autoImplicit false
noncomputable section
namespace Statements

/-! **The IOP of a valid verifier description has fewer than 2^(2^133) values of the weights.** Take separated parameters (`SeparatedParameters`) for the validity checker and the translator of FlashProve. The weights of their IOP take finitely many values, fewer than $2^{2^{133}}$. -/
theorem weightsAreFew
    (pp : SeparatedParameters validityChecker.core translator.core) :
    Finite pp.iop.Weights ∧ (Nat.card pp.iop.Weights).size ≤ 2 ^ 133 := by
  with_reducible_and_instances exact @Proved.weightsAreFew _ pp

end Statements
