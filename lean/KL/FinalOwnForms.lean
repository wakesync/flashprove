-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnForms.lean: two systems whose safeguard and routine follow the index. -/
import KL.FinalOwn
import KL.GlueForms
import KL.FinalInBatch
import KL.Published
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open scoped ENNReal Classical
namespace Final
open KL.Klv
variable {setup : Setup} (provider standIn : Provider setup) (same : standIn.plans = provider.plans) (routines : provider.Routines)
namespace Provider
variable {provider} in
/-- Tables and safeguard at each index. -/
def Routines.hold (weights : setup.Weights) : setup.kernel.Witnesses × setup.kernel.Bare := ((routines weights).2.tables, (routines weights).1)
/-- The arguments of 6 at fixed places and in a batch, with the prover of each index's safeguard and routine. -/
def systemBy : ArgumentSystem := setup.kernel.systemBy provider.planned provider.tables routines.hold provider.somePlaces
end Provider
end Final
namespace Published
open KL.Final FlashProve0160.Bridge
open FlashProve.Compiler.CodeToy.Argument (noFiles)
variable {setup : Final.Setup} (scoreClass : ℕ) (head : List Token)
/-- The system, where safeguard and routine follow the weights. -/
def systemBy (provider : Provider setup) (routines : provider.Routines) : FlashProve0160.ArgumentSystem :=
  toPublished (behind (provider.systemBy routines) (scoreClass :: head) fun weights tokens => setup.nextToken weights (head ++ tokens))
end Published
end KL
