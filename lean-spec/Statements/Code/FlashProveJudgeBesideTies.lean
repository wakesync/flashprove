-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveDeploymentCheck
set_option autoImplicit false
namespace Statements

/-! **The check of a judge model beside same-weights proofs.** This program parses the descriptions. It tests the judge model's random tails as for batch provers (`checkSharing`), and that of the batch labels of the judge model and of a same-weights proof, neither is a prefix of the other. -/
def checkJudgeBesideSameWeights (judge : judgeModelChecker.VerifierDescription)
    (data : judgeModelChecker.ProverDescription) (links : ℕ)
    (ties : List flashProveSameWeightsChecker.Description) : Bool :=
  (judge.raw 0).parsedJudge.any fun F =>
    let T := F.schedules
    decide (∀ g, let S := KL.Klp.Rooms.stack T (data.programs 0) g
      S.only ∧
        S.once + links * S.link + 2 ≤ S.form.1.1.reach S.form.1.2.2.1) &&
    ties.all fun tie => tie.parsed.any fun R =>
      ¬ R.papers.describe <+: T.describe ∧
        ¬ T.describe <+: R.papers.describe

end Statements
