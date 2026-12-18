-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WholeAsked.lean: KL/WholeAlone‡ at a mode that the request picks, and a prover that changes the instance by its secrets. -/
import KL.WholeCore
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference.WithLinks
open CommitAndProve
variable {Ix X PP IVK ISK Pf : Type} {R R' : IndexedRelation Ix X Unit PP}
/-- The prover works on an instance of its own choice. -/
def moving (A : Argument 256 Ix X Unit IVK ISK Pf) (move : ISK → X → X) : Argument 256 Ix X Unit IVK ISK Pf := { A with P key x := A.P key (move key x) }
end VerifiableInference.WithLinks
