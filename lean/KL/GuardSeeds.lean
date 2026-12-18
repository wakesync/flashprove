-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardSeeds.lean: the bit-checked service with all its draws hashed from secret roots. -/
import KL.GuardForm
import KL.GuardNear
import KL.GuardWork
import KL.GuardComplete
import KL.WorkSeeds
set_option linter.unusedSectionVars false
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat
variable {p : ℕ} [Big p]
/-- The service with its draws made by a derivation. -/
@[reducible] noncomputable def seededBitCheck (S : BitCheckedProofService) (D : ∀ provider, Derivation (S.interface (S.announcement provider)).Call) : BitCheckedProofService :=
  { S with service := fun provider weights => (S.service provider weights).derived (D provider) }
/-- The hash queries of the service for a batch. -/
def Pair.batchEffort (S : Pair) : ℕ := S.sizes.start + 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9
end KL
