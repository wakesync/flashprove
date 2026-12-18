-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/ProofServiceArgument.lean: the relation and the argument of the primitive of Library/ZKCP/Definitions, a commit-and-prove argument
that also hides the index (IsZKCPArgWith), for a commit-and-prove service (Face/ProofService) at one provider and one mode.
-/
import FaceProof.ProofServiceArgument

/-!
The argument is that of the service's argument system at a provider and a mode (ArgumentSystem.asArgument): C samples the randomness and
commits, P is the field "prove", V the verifier. The index is the weights, an instance is a prompt and an output, there is no witness, and the
public parameters are trivial.

The simulator is the service's simulator for clients, at what this provider's clients are told. It makes the commitment from the number of
proofs, answers the verifier's hash queries, and makes each proof from the mode, the request and the leak of a batch that holds this request
alone. ProvesOneByOne asks that this leak is a function of the request, the same at all weights (the field "leaks"), so the simulator is told
nothing of the weights that the request does not say. That function may depend on the provider (through claimChoice), which is fixed here and is not hidden. Privacy is the library's stronger form: the environment reads the verifier's whole view and may decline.

The three properties need different premises on the service (Face/ProofServiceOneByOne).
* Index binding needs none, and no honest service: it is the field "sound" of a system.
* Completeness needs that the first batch, of one request, is the prover's.
* Index privacy needs that every batch of one request is the prover's, from every state (ProvesOneByOne). The primitive's prover has no
  memory, and a service has. Zero knowledge of a service says nothing of a prover that is run many times from one state.

No converse is proved. IsSecureWith also asks that the commitment binds to the extracted weights, soundness at each variant of a prompt,
batches of several clients, several modes under one commitment, a rejected receipt for a request outside the relation, and zero knowledge at
such requests. At an argument system taken as a service the last two exclude each other, at an error below 1/2, where the limits allow a batch, the claim holds of a request at some weights and fails
at others and the limit on queries covers the verifier's: its leak says nothing, and the verifier's answer tells whether the request is in the
claim (argued here, no theorem).

The privacy error is the service's within its limits on queries and batches, and 1 beyond them. The primitive asks of a simulator that it
never gives two answers to one query, against every verifier; a service's simulator is known to do so within the limits only. So the
simulator here repeats its first answers (repeating), which changes nothing within the limits.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference.ProofSystem

/-- The relation and the argument of the primitive at a provider and a mode. -/
abbrev relationAt (S : ProofSystem) (provider : S.Provider) (mode : S.Mode) := (S.system provider mode).asRelation (S.relation mode)
abbrev argumentAt (S : ProofSystem) (provider : S.Provider) (mode : S.Mode) := (S.system provider mode).asArgument

end VerifiableInference.ProofSystem
