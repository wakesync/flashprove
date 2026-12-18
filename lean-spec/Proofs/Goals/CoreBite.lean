-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Derive
import Statements.Code.FlashProveMatrixCodes
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
namespace Statements

def Goal.nonMembersHaveMatrices [KL.Final.Intake] : Prop :=
  ∀
    (pp : PublicParameters flashProveChecker),
    let read := flashProveTranslator.read
    let text := pp.spec.resolvedText
    let code := matrixCode pp.description (ofSafeguard := false)
    let code' := matrixCode pp.description (ofSafeguard := true)
    ((∃ data, (flashProveChecker.checkProverDescription
        pp.description data).isSome) →
      ∃ M, ¬ KL.Eval.IsMember text (read.model text (code.tensors M))) ∧
    ∀ G name item, (name, item) ∈ (read.constraints text G).items →
      (match (generalizing := false) item with
        | .question _ tokens | .classifier _ tokens => tokens ≠ []
        | .automaton .. => True
        | .probe P => P.taps ≠ [] ∧ ∃ y ∈ text.families, 0 < y.width.most
        | _ => False) →
      ∃ M block, text.blocks = [block] ∧
        ¬ (read.constraints text (code'.tensors M)).IsMember text block

end Statements
