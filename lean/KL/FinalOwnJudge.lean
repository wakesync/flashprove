-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnJudge.lean: definitions and steps under 4 and 5 for a judge whose way to fill its tables is secret too. -/
import KL.FinalJudgeKeys
import KL.GlueRuns
import KL.GlueDrawn
namespace KL.Final.Judge
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
noncomputable section
/-- A rule to fill the prover's tables that meets the plans, and gives the verdicts, at these secrets. Nothing is asked of it at other secrets. -/
structure Routine (judge : Judge) (plans : Scrolls) (safeguard : judge.Safeguard) (weights : judge.Weights) where
  tables : judge.kernel.Witnesses
  meets : judge.kernel.MeetsAt (plans.plans judge.schedules.pair) (fun _ requests => requests.length ≤ judge.schedules.slots) tables (weights, safeguard)
  verdicts : tables.verdict () (weights, safeguard) = judge.verdicts weights safeguard
end
variable {judge : Judge} (standIn : judge.Provider) {safeguard safeguard' : judge.Safeguard} {weights weights' : judge.Weights}
namespace Proof
variable (routine : Routine judge standIn.plans safeguard weights)
theorem tells_own : judge.kernel.tells routine.tables (weights, safeguard) = Provider.leakWithBits safeguard weights := funext fun ⟨(), _⟩ => by
  simp only [Spun.tells, Spun.reports, routine.verdicts, relation_iff]; rfl
end Proof
end KL.Final.Judge
