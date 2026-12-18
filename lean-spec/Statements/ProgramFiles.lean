-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Compiler
import KL.FinalSystem
set_option autoImplicit false
namespace Statements

/-! **The link proofs of a proof-string tuple.** A proof-string tuple (`ProofStrings`) has a link proof for the weights and one for the safeguard, each of which may be absent. This pair is taken as arrays of bytes (`KL.Final.Links`). -/
def ProofStrings.links (π : ProofStrings) : KL.Final.Links :=
  let b := List.toByteArray
  (π.weights.link.map b, π.safeguard.link.map b)

end Statements
