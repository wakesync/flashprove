-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Honest
import Statements.SoundOnRequests
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Opening to the secrets.** A pair of commitments _opens_ to weights $w$ and a safeguard $g$ under a hash function $h$ if the first is the commitment to $w$ at some randomness (`HolographicProtocol.commit`) and the second is the commitment to $g$ at some randomness (`HolographicProtocol.commitSafeguard`). -/
def HolographicProtocol.Opens (P : HolographicProtocol) (secrets : P.Secrets)
    (hash : Hash) (commitments : ForBoth Commitment) : Prop :=
  (∃ randomness, commitments.weights =
      (P.commit secrets.weights randomness).evaluate hash) ∧
    ∃ randomness, commitments.safeguard =
      (P.commitSafeguard secrets.safeguard randomness).evaluate hash

end Statements
