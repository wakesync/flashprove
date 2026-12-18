-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.ArgumentCalls
import Statements.Code.JudgedArgument
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements
variable {K : ValidityChecker}

/-! **Verifier inputs for a model class with a judge model.** The verifier inputs of both arguments are joined in the way that the argument of `judgedArgument` expects them. -/
def VerifierInputs.withJudge {L} {T : Translator K} {U : Translator L}
    {pp : JudgedParameters K L}
    (x : VerifierInputs (flashProveArgument T pp.served))
    (y : VerifierInputs (judgeArgument U pp.judge)) :
    VerifierInputs (judgedArgument T U pp) where
  modelKey := [x.modelKey]
  constraintsKey := [x.constraintsKey, y.modelKey, y.constraintsKey]
  model := [x.model]
  constraints := [x.constraints, y.model, y.constraints]
  modelProof := [x.modelProof]
  constraintsProof := [x.constraintsProof, y.modelProof, y.constraintsProof]
  key := (x.key, y.key)
  proof := (x.proof, some y.proof)

end Statements
