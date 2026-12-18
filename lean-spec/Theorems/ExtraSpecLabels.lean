-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.LabelsApart
import Proofs.Extra.LabelSpec
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Without a collision, domain separators fix the parsed class definition.** The model class of any separated parameters (`SeparatedParameters`) has the file contents that result from attaching some data files to its parsed class definition (`canonicalTextFixesSpec`).
Take a second choice of separated parameters, and let both pass without a collision (`PassWithoutCollision`) at length variants $i$ and $i'$.
If the commit-key labels of the weights are equal, so are the model parts of the model classes (`KL.Dsl.Spec.modelAlone`).
If the commit-key labels of the safeguards are equal, so are the constraint blocks of the inner class definitions (`KL.Dsl.Spec.inner`).
If the batch labels of $i$ and $i'$ are equal, so are the parsed class definitions. -/
theorem separatorsFixSpec
    (pp : SeparatedParameters validityChecker.core translator.core) :
    let s := pp.spec
    (∃ files, ∃ read ∈ classParser.loadFiles s.toSpec files,
      read.contents = s.contents) ∧
    ∀ pp' i i' hash, PassWithoutCollision hash pp pp' i i' →
      let (s', x, x') := (pp'.spec, pp.separators, pp'.separators)
      (x.label = x'.label → s.modelAlone = s'.modelAlone) ∧
      (x.label' = x'.label' → s.inner.blocks = s'.inner.blocks) ∧
      (x.batchLabel i = x'.batchLabel i' → s.toSpec = s'.toSpec) := by
  with_reducible_and_instances exact @Proved.separatorsFixSpec pp

end Statements
