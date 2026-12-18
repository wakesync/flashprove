-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedJudge.lean: a judge under the key of its index. -/
import KL.FinalKeyedEntry
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L)
open scoped ENNReal NNRat Classical
namespace Judge
variable (judge : Judge)
/-- The check of a seal, and the key that it gives. -/
def sealing := judge.kernel.sealing judge.schedules.describe.length judge.schedules.indexFrame judge.kernel.bareKinds id
def Formed : Prop := judge.kernel.Formed
/-- The client's check and the bit check's reading under a key. -/
def keyedBitCheck : BitCheck := (judge.sealing.bitCheck false).underRule endRule
theorem Proof.granting : grants judge.schedules := let ⟨_, h⟩ := Option.isSome_iff_exists.1 judge.accepted; (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).2
end Judge
end KL.Final
