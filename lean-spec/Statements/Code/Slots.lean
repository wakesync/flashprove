-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Shared
import Statements.Slots
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K} {D : Type}

/-! **Passing safeguard bits.** The safeguard bits of a proof under any parameters (`AnyProof`) _pass_ under a digest $C$ for the model if both of the following hold.

- The proof's domain separators pass for its length variant.
- The check without prompt and output (`HolographicProtocol.checkWithoutMessages`) decides yes for $C$ and the digest that the proof names, on the client's slot (`slotNumber`), the safeguard bits of the request and the opening. -/
def AnyProof.bitsPass (C : Commitment) :
    AnyProof T → DeterministicAlgorithm Bool
  | ⟨pp, r, proof, opening⟩ => do
    let separated ← T.checkSeparators pp.description pp.separators
      (pp.iop.indexOf proof.layout)
    pure (separated && (← decides (pp.iop.checkWithoutMessages C
      proof.strings.safeguardCommitment
      ⟨slotNumber proof.strings.slotString, r.bits, opening⟩ proof)))

end Statements
