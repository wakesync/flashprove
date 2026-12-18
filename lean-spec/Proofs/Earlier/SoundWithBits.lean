-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.SoundOnRequests
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
namespace Statements

/-! **Soundness with bits.** Let $\mathcal E$ and $\mathcal E'$ extract weights and safeguards from the committer's queries alone. A protocol $\Pi$ is _sound with bits_ if the following holds. This is shown for every verifier description (`bindingAndSound`).
- $\Pi$ is sound over many proofs with $\mathcal E$ (`SoundForManyWith`);
- the commitment to weights is binding with $\mathcal E$ (`BindsWith`);
- $\Pi$ is sound on requests with $\mathcal E$ and $\mathcal E'$ (`SoundOnRequests`);
- the commitment to safeguards (`HolographicProtocol.commitSafeguard`) is binding with $\mathcal E'$.

Both kinds of soundness have the error for $k$ proofs (`soundnessErrorForMany`), and binding has its own (`fixedBindingError`). See also `Proved.soundWithSmallerError`. -/
def HolographicProtocol.SoundWithBits (P : HolographicProtocol)
    (extractor : Commitment → Trace → Option P.Weights)
    (extractor' : Commitment → Trace → Option P.Safeguard) : Prop :=
  SoundForManyWith P extractor soundnessErrorForMany ∧
  BindsWith P.commit extractor fixedBindingError ∧
  SoundOnRequests P extractor extractor' soundnessErrorForMany ∧
  BindsWith P.commitSafeguard extractor' fixedBindingError

end Statements
