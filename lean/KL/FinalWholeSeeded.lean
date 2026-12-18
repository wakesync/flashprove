-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalWholeSeeded.lean: statement 6 with hashed coins, for rooms and for kits on one commitment to the weights, as in KL/FinalSeeded‡. -/
import KL.FinalWholeCheck
import KL.FinalLinks
import KL.SeededArgument
import KL.DrawnArgument
noncomputable section
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
attribute [local irreducible] RandomizedOracleAlgorithm.QueryBound
/-- The price of the seeds, on top of the error with fresh coins. -/
def withSeeds [Lifetime] (error : ℕ → ℕ → ℝ≥0∞) (queries proofs : ℕ) : ℝ≥0∞ := error queries proofs + Lifetime.square / 2 ^ 199
namespace Beside
/-- For each kit its secrets, and the randomness of its commitments and links. -/
abbrev Keys (J : Beside) : Type := ∀ kit, let Drawn := ((J.sets kit).setup 0).kernel.Both ((J.site kit).provider.planned 0) × Salts; (J.member kit).Secrets × Drawn × List Drawn
end Beside
end KL.Final
