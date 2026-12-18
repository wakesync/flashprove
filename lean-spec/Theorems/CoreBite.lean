-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.Derive
import Proofs.Extra.Bite
set_option autoImplicit false
noncomputable section
namespace Statements

/-! **Non-vacuity: some matrices are read as non-members.** Take public parameters (`PublicParameters`), the two codes for matrices of their verifier description (`matrixCode`), and the tensor readers of the translator (`TensorReaders`) at the resolved class definition.
If some prover description passes the prover-description check (`ValidityChecker`), then the model read off the tensors of some matrix isn't a member (`KL.Eval.IsMember`).
Let the constraint set (`KL.Eval.ConstraintSet`) read off some tensors have a question safeguard or classifier safeguard with a nonempty list of tokens, an automaton safeguard, or a probe with a probed layer (`KL.Eval.Constraint`). In the last case, let some model block have a positive upper bound on the model width `d_model` (`KL.Dsl.Value.most`). Then the resolved class definition has one constraint block, and the constraint set read off the tensors of some matrix isn't a member of it (`KL.Eval.ConstraintSet.IsMember`). -/
theorem nonMembersHaveMatrices
    (pp : PublicParameters validityChecker.core) :
    let read := translator.core.read
    let text := pp.spec.resolvedText
    let code := translator.matrixCode pp.description (ofSafeguard := false)
    let code' := translator.matrixCode pp.description (ofSafeguard := true)
    ((∃ data, (validityChecker.core.checkProverDescription
        pp.description data).isSome) →
      ∃ M, ¬ KL.Eval.IsMember text (read.model text (code.tensors M))) ∧
    ∀ G name item, (name, item) ∈ (read.constraints text G).items →
      (match (generalizing := false) item with
        | .question _ tokens | .classifier _ tokens => tokens ≠ []
        | .automaton .. => True
        | .probe P => P.taps ≠ [] ∧ ∃ y ∈ text.families, 0 < y.width.most
        | _ => False) →
      ∃ M block, text.blocks = [block] ∧
        ¬ (read.constraints text (code'.tensors M)).IsMember text block := by
  with_reducible_and_instances exact @Proved.nonMembersHaveMatrices _ pp

end Statements
