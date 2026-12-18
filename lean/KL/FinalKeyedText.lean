-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedText.lean: the error for the served model and its judges in one game, under keys. After KL/FinalText and KL/FinalPolicy. -/
import KL.FinalKeyedJudgeAny
import KL.FinalPolicy
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
namespace Keyed
variable (judges : ℕ)
def errorForTheText (judges queries checks : ℕ) : ℝ≥0∞ := errorForAnyFiles queries checks + judges * collisionError (queries + checks * 2 ^ 49)
end Keyed
end
end KL.Final
