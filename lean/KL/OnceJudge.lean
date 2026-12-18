-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceJudge.lean: a judge's verifier under keys for the batch and for the one-time files. -/
import KL.FinalKeyedJudge
import KL.PathsOuterSystem
noncomputable section
namespace KL.Final.Judge
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
variable (judge : Judge)
def onceFrame (guard : Bool) : Bytes := bif guard then judge.schedules.guard.indexFrame else judge.schedules.model.indexFrame
/-- The checks of all seals, the keys that they give, and the honest indexers. -/
def outer := judge.kernel.outer judge.onceFrame judge.schedules.describe.length judge.schedules.indexFrame judge.kernel.bareKinds id
/-- As PublicFiles.FormedOnce. -/
def FormedOnce : Prop := judge.Formed ∧ judge.kernel.FormedOnce ∧ ((∀ guard, judge.kernel.hasIndex guard) → judge.onceFrame false ≠ judge.onceFrame true) ∧ ∀ guard, judge.kernel.hasIndex guard → judge.onceFrame guard ≠ judge.schedules.indexFrame
/-- The client's check and the bit check's reading under keys. -/
def onceBitCheck : BitCheck := (judge.outer.bitCheck false).underRule endRule
end KL.Final.Judge
