-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.HonestService
import Statements.Integers
import Statements.Placements
import KL.FinalSystem
import Proofs.Iop.Requests
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Verification splits into a check of prompt and output and a check of the safeguard bits.** Fix a protocol (`HolographicProtocol`) and a hash function. A request passes the full request check (`HolographicProtocol.checkAll`) if and only if the following conditions hold.

- The batch layout allows its score and temperature.
- The proof names the second commitment.
- The compiled verifier accepts score, prompt and output (`HolographicProtocol.verify`).
- The safeguard bits pass the check without prompt and output at the client's slot (`HolographicProtocol.checkWithoutMessages`).

In the last check, any string may replace the client string. -/
theorem requestInTwoChecks (P : HolographicProtocol) (h : Hash)
    (C C' : Commitment) (r : ProofRequest) (p key)
    (strings : ProofStrings) (opening other : Bytes) :
    let x := r.score :: r.prompt
    (decides (P.checkAll C C' r (p, key, strings) opening)).evaluate h ↔
      P.Allows p x ∧ strings.safeguardCommitment = C' ∧
      (P.verify C x r.output (p, key, strings)).evaluate h ∧
      (decides (P.checkWithoutMessages C C'
        ⟨slotNumber strings.slotString, r.bits, opening⟩
        (p, key, { strings with slotString := other }))).evaluate h := by
  with_reducible_and_instances exact @Proved.requestInTwoChecks P h C C' r p key strings opening other

end Statements
