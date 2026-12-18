-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Shared
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **The indexer, with or without the check of domain separators.** Separated parameters have two indexers (`KeyedIOP.oldCompiled`). The first is that of FlashProve, which refuses unless the domain separators pass (`oldArgument`). The second omits this test and never refuses. A claim holds _under either indexer_ if it holds when all parameters have the first, and when all have the second. Simulators may differ between the two cases. -/
abbrev SeparatedParameters.indexer (pp : SeparatedParameters K T)
    (checked : Bool) : DeterministicAlgorithm (Option pp.iop.Keys) :=
  (pp.translated.oldCompiled pp.onTensors
    (if checked then pp.separatorsPass else pure true) :
    PreprocessingArgument tensorRelation).index

/-! **The two indexers of co-committed batch provers.** Each runs the indexers of its kind for all batch provers in turn, as in `SharedParameters.index`. -/
abbrev SharedParameters.indexer (z : SharedParameters K T)
    (checked : Bool) :
    DeterministicAlgorithm (Option (∀ i, (z.member i).iop.Keys)) :=
  allIndexers fun i => (z.member i).indexer checked

end Statements
