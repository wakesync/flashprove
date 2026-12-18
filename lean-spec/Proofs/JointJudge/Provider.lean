-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftJudgeService
import Proofs.JointSource.Chair

/-! A judge's plans with witnesses give a provider of the implementation, and a seat. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.JointJudge
open Statements Proofs.Prover Proofs.Judges HashCore.F128
open Top (tapeOf)
open Proofs.Plans (tapesOf)

variable {J : Judge} {plans : JudgeProverSetup J} {W : (src J).kernel.Witnesses} (A : AreTables plans W)

def provider : (src J).Provider where
  plans := plans.description
  accepted := plans.accepted
  tables := W
  meets := A.meets
  admits := by
    obtain ⟨x⟩ := (provides plans).1
    funext _ l
    exact propext ((A.admits ((secretsEquiv J).symm x).1 l).trans (iff_of_eq (congrArg (· ≤ _) (List.length_map _))))
  verdicts := by
    funext _ x texts slot
    obtain ⟨secrets, rfl⟩ := (secretsEquiv J).surjective x
    exact (congrFun₂ (A.verdict secrets default) texts slot).trans (verdictAt_eq J _ _ _ _ slot)

def tables : (provider A).Tables := ⟨W, A.meets, rfl, rfl⟩

variable {budget : ChosenProofBound} (renews : AllowsLinks J.contents.schedules plans.description budget.links budget.batches)

include renews in
theorem provider_renews : (provider A).Renews (srcBudget budget) :=
  have r := (Counts.renews_eq ..).1 renews
  ⟨r.1, r.2.1.2, r.2.1.1, r.2.2⟩

abbrev sealOf (F : Frames J) : KL.Final.JudgeSeal := ⟨F.frame, F.frame', F.proofFrame, F.proofFrame', F.description, F.indexFrame, F.onceFrame⟩
@[reducible] def seat (F : Frames J) : KL.Final.Chair := .judge (src J) (provider A) (srcBudget budget) (provider_renews A renews) (sealOf F)

theorem seat_troupe (F) : (seat A renews F).troupe (tables A) = (provider A).troupe := rfl

end Proofs.JointJudge
