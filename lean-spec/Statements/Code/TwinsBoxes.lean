-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PublishedBoxes
import Statements.Code.Earlier.Twins
import Proofs.Family.BuiltTwins
set_option autoImplicit false
open scoped ENNReal Classical
namespace Statements

/-! **The published same-weights protocols of FlashProve.** There is one same-weights protocol (`ExplicitSameWeights`) for each name (`PublishedSameWeights`). -/
noncomputable def sameWeightsProtocols (files : AuxiliaryFiles) :
    PublishedSameWeights → ExplicitSameWeights :=
  fun name => let served := name.claim.served
    if _ : served.Expands
    then (served.expandedTwin files).protocol served.claim else .rejecting

/-! **The same-weights verifiers of FlashProve.** For each name, the _same-weights verifier_ takes an option for logging, two digests, a request to prove, a proof-string tuple and an opening. It returns a decision. -/
def sameWeightsVerifier (files : AuxiliaryFiles) :
    PublishedSameWeights → (logging : Bool) →
    (C M : Commitment) → ProofRequest → ProofStrings → (opening : Bytes) →
    Bool :=
  fun name => Readable.twinVerifierOf (name.claim.served.rooms.2 0)
    files.circuits

end Statements
