-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Protocols without secrets, layouts and provers, whose checks all fail. -/
import Statements.Code.Earlier.Twins
namespace Statements
def HolographicProtocol.rejecting : HolographicProtocol :=
  let S : Encoding Empty := ⟨⟨0, 0, .whole false⟩, ⟨0, 0, .whole false⟩, Unit, nofun, 0, nofun, fun _ _ _ _ _ => .reject, fun _ _ _ _ _ => .reject, none, [], []⟩
  { Weights := Empty, Safeguard := Empty, weights := S, safeguard := S, randomString := [], nextToken := nofun, ValidOutput := nofun, bits := nofun, bitsAt := nofun
    WellFormed _ _ := False, BatchLayout := Empty, maxBatchSize _ := 0, describe _ := ([], []), Admitted _ _ := False, Allows _ _ := False, indices := [], indexOf _ := 0
    BatchResult := Empty, onlineBatch _ _ _ _ _ _ := .reject, maskLength _ := 0, acceptsSlot := nofun, readBits := nofun }
def ExplicitProtocol.rejecting (claim : ProtocolClaim) : ExplicitProtocol claim := ⟨.rejecting, nofun, nofun, ∅⟩
def ExplicitSameWeights.rejecting : ExplicitSameWeights := ⟨.rejecting, nofun, nofun, ∅, ∅⟩
end Statements
