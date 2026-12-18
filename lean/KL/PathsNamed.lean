-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsNamed.lean: the name of a batch under a key, and verdicts by name at members with seals. -/
import KL.Counted
import KL.RootNames
import KL.PathsMember
import KL.BondGame
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference ByName
open scoped ENNReal
namespace Paths
variable {Mode Tag W S V : Type}
/-- Key.batch, which also gives the last transcript. -/
def Key.ended {P : Protocol W S V} (K : Key P) (cs : Commitment × Commitment) (files : ProofFiles) (kept : KeptDigests) : Check ((Bytes × P.Outcome) × Transcript) :=
  endedWith { P with rounds := K.rounds } [(K.name, K.shape, K.root)] cs files kept
end Paths
end KL
