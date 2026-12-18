-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueForms.lean: lemmas under KL/FinalOwnForms. One request in a proof, where tables and safeguard follow the index. -/
import KL.GlueRuns
import KL.SeededArgument
import KL.DrawnArgument
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open scoped ENNReal Classical
namespace Spun
section
variable {p : ℕ} [Big p] (S : Spun p) (H : PairPlans) (W : S.Witnesses) (hold : S.model.Weights → S.Witnesses × S.Bare) (mode : S.Mode)
/-- The compiled system, with the prover of each index's tables and safeguard. Committer and verifier read neither. -/
def systemBy : ArgumentSystem := let one := S.ruledSystem H W W.blank mode
  { Weights := S.model.Weights, PublicParameters := Unit, publicParameters _ := (), CommitmentRandomness := S.Both H × Salts, Proof := ProofFiles, nextToken := one.nextToken
    sampleCommitmentRandomness := one.sampleCommitmentRandomness, commit := one.commit, verify := one.verify, prove w := (S.ruledSystem H (hold w).1 (hold w).2 mode).prove w }
end
end Spun
end KL
