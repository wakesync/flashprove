-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.BlackBoxes
import Proofs.Core.InSteps
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The full request check equals the checks of keys, commitments and request in a row.** Take an IOP (`HolographicProtocol`), a hash function, a digest for the weights, a digest for the safeguard, a request to prove (`ProofRequest`), a proof and an opening (`HolographicProtocol.readOpening`). For each secret, the commit string is split into a commitment and a commit proof (`Encoding.split`), and so is the link proof, if there is one. The _commitment check_ of the secret passes if the commit key among the strings of its commitment (`SecretStrings`) passes the key check (`Encoding.keyPasses`) and the verifiers of commit string and link proof accept under this key (`Encoding.verify`). The _latest commitment_ of the secret is that of the link proof, or else that of the commit string.
The full request check passes (`HolographicProtocol.checkAll`) if and only if the following conditions hold.

- The proof names the given digest for the safeguard.
- Its index key (`IndexKey`) passes the key check (`HolographicProtocol.keyPasses`).
- The commitment checks of both secrets pass.
- The verifier of a request accepts with the latest commitments (`HolographicProtocol.verifyRequest`). -/
theorem checkAllInSteps (P : HolographicProtocol) (hash : Hash)
    (C C' : Commitment) (r : ProofRequest) (p : P.BatchLayout)
    (key : IndexKey) (π : ProofStrings) (opening : Bytes) :
    let Pass {Secret} (S : Encoding Secret) ofSafeguard C
        (own : SecretStrings) : Prop :=
      let accepts linking proofString :=
        let (cm, proof) := S.split C proofString
        (S.verify ofSafeguard linking P.drawString own.key cm
          proof).evaluate hash
      (S.keyPasses own.key).evaluate hash ∧
        accepts (linking := false) own.commitString ∧
        ∀ link ∈ own.link, accepts (linking := true) link
    let current {Secret} (S : Encoding Secret) C (own : SecretStrings) :=
      let (cm, _) := S.split C (own.link.getD own.commitString); cm
    (decides (P.checkAll C C' r (p, key, π) opening)).evaluate hash ↔
      π.safeguardCommitment = C' ∧ (P.keyPasses p key).evaluate hash ∧
      Pass P.weights (ofSafeguard := false) C π.weights ∧
      Pass P.safeguard (ofSafeguard := true) C' π.safeguard ∧
      (P.verifyRequest p key (current P.weights C π.weights)
        (current P.safeguard C' π.safeguard) r
        ⟨π.weights.copy, π.safeguard.copy, π.batch, π.slotString,
          opening⟩).evaluate hash := by
  with_reducible_and_instances exact @Proved.checkAllInSteps P hash C C' r p key π opening

end Statements
