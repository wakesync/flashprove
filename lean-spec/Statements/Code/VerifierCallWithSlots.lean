-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveStoringVerifier
set_option autoImplicit false
namespace Statements

/-! **The call of the verifier program, with safeguard bits by slot.** This is the call of `runVerifier` with requests by slot beside the others. -/
def runVerifierWithSlots
    (description : flashProveChecker.VerifierDescription)
    (build : ℕ) (logging : Bool) (i : ℕ)
    (batchLayout : Option Bytes) (C : Commitment) (proof : ProofStrings)
    (requests : List (ProofRequest × Bytes × Bytes))
    (bySlot : List SlotRequest) : List Bool × List Bool :=
  let b := List.toByteArray
  let raw := description.raw (.ofNat _ i)
  KL.Entry.verifyFile (toString build) raw.statement logging C
    proof.safeguardCommitment proof.shared (batchLayout.map b) proof.links
    (raw.cached (toString build))
    (requests.map fun (r, client, opening) =>
      ⟨(r.score :: r.prompt, r.output, b client), r.bits, b opening⟩)
    (bySlot.map fun x => ⟨x.slot, x.bits, b x.opening⟩)

/-! **The calls of the verifier program on files, with safeguard bits by slot.** These are the calls on files (`cachingCalls`) with requests by slot as the further list. -/
def cachingVerifierWithSlots (build : ℕ) (bySlot : List SlotRequest) :
    CachingVerifier flashProveChecker :=
  cachingCalls build
    (bySlot.map fun x => ⟨x.slot, x.bits, x.opening.toByteArray⟩)

/-! **The printed digest of a call on a commitment cache.** The program computes it from the hash of the file, the batch and its layout. -/
def printedDigest (hash : Bytes) (B : ClientBatch) : Bytes :=
  let b := List.toByteArray
  (KL.Entry.filesDigest (b hash) (b B.proof.batch) (B.batchLayout.map b)).toList

end Statements
