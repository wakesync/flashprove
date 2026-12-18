-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveChecks
set_option autoImplicit false
namespace Statements

/-! **The call of the verifier program.** This applies the function that the verifier program calls to the cached check of length variant $i$ (`RawVerifierDescription.cached`), a batch layout, a digest for the weights, the strings of one batch, and requests with their clients' strings and openings. It returns the answers to the requests. The version is the number of a build, in decimal digits. -/
def runVerifier (description : flashProveChecker.VerifierDescription)
    (build : ℕ) (logging : Bool) (i : ℕ)
    (batchLayout : Option Bytes) (C : Commitment) (proof : ProofStrings)
    (requests : List (ProofRequest × Bytes × Bytes)) : List Bool :=
  let b := List.toByteArray
  let raw := description.raw (.ofNat _ i)
  Prod.fst <| KL.Entry.verifyFile (toString build) raw.statement logging C
    proof.safeguardCommitment proof.shared (batchLayout.map b) proof.links
    (raw.cached (toString build))
    (requests.map fun (r, client, opening) =>
      ⟨(r.score :: r.prompt, r.output, b client), r.bits, b opening⟩) []

end Statements
