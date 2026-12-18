-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.ProverDescriptions
import Proofs.Earlier.VerifierDescription
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
namespace Statements

/-! **Free arrays of a batch.** An array is _free_ for a length variant and its prover description if it isn't one of the committed matrices (arrays $5$ and $12$), a public array, or an array (`arraysOfRules`) of the rules and equations of the batch's prover program (`batchProgramOf`). -/
def IsFreeArray (T : KL.Klv.Papers) (proverDescription : KL.Klv.Scrolls)
    (i : ℕ) : Prop :=
  i ∉ [5, 12] ++ T.part.data.map (·.1) ++
    [T.part.rules.getD 0 {},
      proverDescription.batch.1.promised.getD 0 {},
      ⟨(proverDescription.fills.getD 0 {}).knows, []⟩,
      ⟨T.index.carried, []⟩].flatMap arraysOfRules

end Statements
