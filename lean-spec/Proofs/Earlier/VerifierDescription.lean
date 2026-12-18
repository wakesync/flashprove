-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.VerifierDescription
import Proofs.Earlier.Integers
import Proofs.Earlier.Protocol
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Verifier descriptions that fix no part of the weights.** The further settings of a verifier description (`ParsedVerifierDescription`) have four options on parts of the weights, of which only `whole` and `shown` restrict them (`HasFixedParts`). The verifier description _fixes no part of the weights_ if it uses none of the four. What the tensor layout or the name of the model fixes (`AllowsTensors`) isn't counted. -/
def ParsedVerifierDescription.FixNothing {models}
    (verifierDescription : ParsedVerifierDescription models) : Prop :=
  ∀ s ∈ verifierDescription.settings 0, s.1.fixes.idle

end Statements
