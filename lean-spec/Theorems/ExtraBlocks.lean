-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.Derive
import Proofs.Pair.Families
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Each model block has a committed model, and under conditions one request is valid for all.** Take public parameters for a prover (`ProverParameters`) whose resolved class definition passes the test of model blocks (`CheckerProgram`), and a specified provider for the set of all secrets. There are constraints, a key, a request and two lists of safeguard bits with the properties below. Say that a model block is _realized with_ a list of safeguard bits if the following holds.

- The key supports the request with these safeguard bits.
- The provider's domain (`PreprocessingArgument.Provider`) has a pair of the constraints and a model that instantiates the model block (`KL.Eval.Network.Instantiates`), and the request with these safeguard bits is valid for this pair in the served part of the model class (`Spec.served`).
Each model block is realized with one of the two lists.
A model block in int_hybrid (`KL.Dsl.Scheme`) is realized with both lists, possibly by different models.
Consider all subexpressions of the fields of all model blocks (`KL.Dsl.Model.field`, `KL.Dsl.Value.parts`). Let the field `residual_gain` be `private` or `none` in each of them, where a missing field counts as `none` (`KL.Dsl.Value.field`). Then each model block is realized with the first list. -/
theorem blocksHaveSecrets (pp : ProverParameters validityChecker.core)
    (passes : validityChecker.modelBlocksPass pp.spec.resolvedText) :
    let A := flashProveArgument translator.core pp.toPublicParameters
    ∀ P ∈ pp.providers translator.core .univ,
      ∃ g key, ∃ request : Request, ∃ first second,
      ∀ block ∈ pp.spec.resolvedText.families,
        let Gives bits :=
          let r : Request := { request with bits }
          A.Serves key r ∧ ∃ w, P.Holds w g ∧
            (match P.model w with
              | .transformer N | .hybrid N | .general N | .bf16 N =>
                N.Instantiates block) ∧
            specRelation.IsValid pp.spec.served
              (P.model w) (P.constraints g) r
        (∃ bits ∈ [first, second], Gives bits) ∧
        (block.scheme = .hybrid →
          ∀ bits ∈ [first, second], Gives bits) ∧
        ((∀ other ∈ pp.spec.resolvedText.families, ∀ v ∈ other.value.parts,
            v.field "residual_gain" ∈ [.secret, .word "none"]) →
          Gives first) := by
  with_reducible_and_instances exact @Proved.blocksHaveSecrets _ pp passes

end Statements
