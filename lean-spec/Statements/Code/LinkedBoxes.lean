-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.BuiltLinked
set_option autoImplicit false
open scoped ENNReal Classical
namespace Statements

/-! **The linked provers of FlashProve.** Take published same-weights protocols, two numbers for each served protocol, which name the commitments that it uses, and a set of secrets. These are the _specified linked provers_ (`LinkedProvers`). They may depend on the secrets. -/
noncomputable def linkedProvers (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (number : Fin (last + 1) → ForBoth ℕ) :
    let P i := ((publishedProtocols files).protocol (name i).claim.served).iop
    let T i := (sameWeightsProtocols files (name i)).iop
    SpecifiedLinkedProvers P T :=
  ⟨Proofs.linkedAt files name number⟩

end Statements
