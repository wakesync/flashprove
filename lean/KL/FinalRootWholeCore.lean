-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootWholeCore.lean: the compiler's services under a root, as arguments. The two proofs named plays are those of KL/WholeAlone‡ and KL/WholeCore. -/
import KL.WholeCore
import KL.ByMode
import KL.SingleLinks
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Whole
open Kits hiding marks
open VerifiableInference Ride Star Function WithLinks CommitAndProve
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {Report Ix K Pf E F : Type} {rule : HashRule}

/-! ## One service with links -/
namespace Alone
variable (A : Node Report) (x : A.Secrets) (more : A.T.Randomness → RA E)
abbrev rooted : Service (A.face.also E) := (A.service x).also fun σ => more σ.2.2.1
end Alone
end FlashProve.Compiler.Whole
