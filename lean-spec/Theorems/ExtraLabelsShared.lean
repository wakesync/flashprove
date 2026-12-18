-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.LabelsApart
import Proofs.Extra.LabelShared
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Commit-key and proof labels that agree without a collision at one hash function can agree at every hash function.** There is an algorithm for each value of the separated parameters (`SeparatedParameters`) such that the following holds. Each algorithm makes at most $2^{12}$ hash queries and returns, at every hash function, domain separators that pass at it (`SeparatedParameters.separatorsPass`).
Take two values of the separated parameters whose domain separators $x$ and $x'$ (`DomainSeparators`) pass without a collision at some hash function, both for length variant $0$ (`PassWithoutCollision`). Take any hash function, and let $y$ and $y'$ be the domain separators that the two algorithms return at it.
Let $x$ and $x'$ have the same commit-key label for the weights. Then so do $y$ and $y'$. If $x$ and $x'$ also have the same proof label for the weights, then so do $y$ and $y'$.
Let $x$ and $x'$ have the same commit-key label for the safeguard. Then so do $y$ and $y'$. If $x$ and $x'$ also have the same proof label for the safeguard, then so do $y$ and $y'$. -/
theorem separatorsCanAgree :
    let Parameters := SeparatedParameters validityChecker.core translator.core
    ∃ A : Parameters → DeterministicAlgorithm DomainSeparators,
      (∀ pp, (A pp).toRandomized.QueryBound (2 ^ 12) ∧ ∀ hash,
        let made : Parameters := { pp with separators := (A pp).evaluate hash }
        made.separatorsPass.evaluate hash = true) ∧
      ∀ pp pp' : Parameters, (∃ hash, PassWithoutCollision hash pp pp' 0 0) →
      ∀ hash,
        let (x, x') := (pp.separators, pp'.separators)
        let (y, y') := ((A pp).evaluate hash, (A pp').evaluate hash)
        (x.label = x'.label → y.label = y'.label ∧
          (x.proofLabel = x'.proofLabel → y.proofLabel = y'.proofLabel)) ∧
        (x.label' = x'.label' → y.label' = y'.label' ∧
          (x.proofLabel' = x'.proofLabel' →
            y.proofLabel' = y'.proofLabel')) := by
  with_reducible_and_instances exact @Proved.separatorsCanAgree

end Statements
