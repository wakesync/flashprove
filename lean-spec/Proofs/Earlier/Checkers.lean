-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Checkers
import Proofs.Earlier.ModelSpecClaims
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Usable verifier descriptions and prover descriptions.** A verifier description (`ParsedVerifierDescription`) with a prover description for length variant $0$ is _usable_ with $m$ batches and $n$ renewals if the following conditions hold.

A copy suffices for exactly $m$ batches (`batchesPerCopy`), $n \ge 1$, and the prover description allows $\min(n, 2^{15})$ renewals with $m$ batches on each copy (`AllowsLinks`).
Let the constrained model of the verifier description be the one that length variant $0$ gives on this page (`constrainedModelOf`). Then, within the greatest length of each length variant, any weights have a valid output (`Parameters.ValidOutput`), and a well-formed output that isn't valid. -/
def ParsedVerifierDescription.Usable {models}
    (verifierDescription : ParsedVerifierDescription models)
    (proverDescription : KL.Klv.Scrolls) (m n : ℕ) : Prop :=
  let T := (verifierDescription.contents 0).schedules
  batchesPerCopy T proverDescription = m ∧ 1 ≤ n ∧
    AllowsLinks T proverDescription (min n (2 ^ 15)) m ∧
    ∀ i (w : verifierDescription.iop.Weights),
      verifierDescription.toConstrainedModel ∈
        constrainedModelOf (verifierDescription.variant 0) →
      let Φ := { verifierDescription.parameters 0 with
        longest := (verifierDescription.parameters i).longest }
      (∃ x y, Φ.ValidOutput w x y) ∧
        ∃ x y, Φ.WellFormed x y ∧ ¬ Φ.ValidOutput w x y

end Statements
