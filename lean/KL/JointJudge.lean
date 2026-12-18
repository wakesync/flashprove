-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointJudge.lean: a judge's provider as a part of KL/Star. -/
import KL.FinalJudgeKeys
import KL.StarSpun
noncomputable section
namespace KL.Final.Judge.Provider
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {judge : Judge} (provider : judge.Provider) (budget : LinkBudget)
def node : Star.Node ℕ := judge.kernel.node provider.planned provider.tables (provider.plans.links judge.schedules.pair) () budget
end KL.Final.Judge.Provider
