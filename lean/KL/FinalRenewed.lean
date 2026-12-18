-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRenewed.lean: with renewals, what clients and watchers without slots see where no bit check is asked. -/
import KL.FinalMore
namespace KL.Final
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
variable {setup : Setup} (provider : Provider setup) (budget : LinkBudget)
noncomputable section
namespace Provider
/-- The scores and numbers of the corrupted requests. A renewal tells nothing but that it happens. -/
def clientLeakWithLinks (weights : setup.Weights) (batch : VerifiableInference.Batch (Option setup.Places)) : PMF ((List (Option ℕ) × Option (List Bool × List ℕ)) × Unit) :=
  let scores := provider.scores weights batch
  PMF.pure (if batch.mode.isSome then (scores, some (scores.map (·.isSome), numbers batch)) else (batch.corrupted.map fun _ => none, none), ())
end Provider
end
end KL.Final
