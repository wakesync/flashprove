-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.Boxes
import Statements.Surface.Twins
import Statements.Code.TwinsBoxes
set_option autoImplicit false
namespace Statements

@[reducible] noncomputable def ExplicitSameWeights.slim (T : ExplicitSameWeights) : Surface.ExplicitSameWeights :=
  ⟨T.iop.slim, T.model, T.reference, T.domain, {H | ∃ x ∈ T.provers, H = x.provers.joining x.join}⟩

namespace Surface
/-- The black box of the published same-weights protocols. -/
noncomputable def sameWeightsProtocols (files : AuxiliaryFiles) : ProtocolName → ExplicitSameWeights :=
  fun name => (Statements.sameWeightsProtocols files name.old).slim

/-- The black box of the same-weights verifiers. -/
def sameWeightsVerifier (files : AuxiliaryFiles) : ProtocolName →
    (C C₀ : Commitment) → ProofRequest → SharedProof → SlotProof → Bool :=
  fun name C C₀ r π part => Statements.sameWeightsVerifier files name.old false C C₀ r ⟨π.weights, π.safeguard, C₀, π.batch, part.1⟩ part.2
end Surface
end Statements
