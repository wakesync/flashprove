-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGames
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The decision on a request with BLAKE2b.** Take an IOP, a batch layout $p$ or $\bot$, an index key $\mathsf{ik}$, a commitment $C$ to the weights and a proof-string tuple $\Psi$ (`ProofStrings`) with the commitment $C'$ to the safeguard. The _decision_ on a request $r$ with client string $c$ and opening $o$ is $0$ if $p = \bot$. Otherwise it is $1$ if and only if the full request check (`HolographicProtocol.checkAll`) decides yes (`decides`) with BLAKE2b (`blake2bHash`) on $C$, $C'$, $r$, $o$ and the proof $(p, \mathsf{ik}, \Psi[c])$, where $\Psi[c]$ is $\Psi$ with the client string $c$. -/
def HolographicProtocol.decision (P : HolographicProtocol)
    (layout : Option P.BatchLayout) (key : IndexKey) (C : Commitment)
    (strings : ProofStrings) : ProofRequest × Bytes × Bytes → Bool
  | (r, slotString, opening) =>
    match layout with
    | none => false
    | some p =>
      (decides (P.checkAll C strings.safeguardCommitment r
        (p, key, { strings with slotString }) opening)).evaluate blake2bHash

end Statements
