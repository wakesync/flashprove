-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedMember.lean: a commit proof that passes alone gives an extracted secret. -/
import KL.KeyedFacts
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference KL.Final
open CommitAndProve.Preprocessing (Argument Linking Relation CheatsAtMost)
open scoped ENNReal Classical
namespace Proof
open HashCore hiding Bytes
open HashCore.Game
section
variable {Name Secret : Type} [DecidableEq Name] (part : Committed Name Secret) (pieces : List Bytes)
/-- The check of a whole one-time file. -/
def lone (c : Commitment) (file : Bytes) : Check (Bytes × Bytes × Bytes) := do part.first (← drawString pieces) c file none
end
end Proof
end KL.Keyed
