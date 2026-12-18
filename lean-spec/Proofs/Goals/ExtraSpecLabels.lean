-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Code.LabelsApart
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

def Goal.separatorsFixSpec : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator),
    let s := pp.spec
    (∃ files, ∃ read ∈ attachFiles s.toSpec files,
      read.contents = s.contents) ∧
    ∀ pp' i i' hash, PassWithoutCollision hash pp pp' i i' →
      let (s', x, x') := (pp'.spec, pp.separators, pp'.separators)
      (x.label = x'.label → s.modelAlone = s'.modelAlone) ∧
      (x.label' = x'.label' → s.inner.blocks = s'.inner.blocks) ∧
      (x.batchLabel i = x'.batchLabel i' → s.toSpec = s'.toSpec)

end Statements
