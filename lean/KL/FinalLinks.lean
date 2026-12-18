-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalLinks.lean: statement 6 on renewed copies. The head of KL/SingleLinks tells the limits. -/
import KL.FinalMore
import KL.SingleLinks
noncomputable section
namespace KL.Final
open KL.Klv KL.Ends FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Single
open scoped ENNReal
variable {setup : Setup} (provider : Provider setup) (safeguard : setup.Safeguard) (budget : LinkBudget)
def privacyErrorOnCopies [Lifetime] (hashes queries proofs : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 ∧ proofs + budget.links ≤ Lifetime.turns then Lifetime.error hashes else 1
end KL.Final
