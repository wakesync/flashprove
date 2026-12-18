-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherRounds.lean: general theorems on the compiler. Several prompts follow in FurtherRoundEach. Kept digests and helper files are not covered.
The compiler's theorems are in the random oracle model, for classical adversaries, with the protocol fixed before the hash function
is drawn; they say nothing of BLAKE2b.
-/
import FaceProof.RoundFinal
import FaceProof.WithoutWork

set_option autoImplicit false
open VerifiableInference

namespace FlashProve.Final
open Compiler

section
variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors} {queries : ℕ}

/-- **The compiler keeps soundness**, for every round-by-round sound, regular protocol whose verifier's queries are bounded. Beyond regularity
(at most 256 bits, then a toss) it needs no bound on the work: the compiled verifier tests each proof of work, and the prover pays for it in queries. -/
theorem compilerSound {claim} {sound : protocol.RoundByRound extract extract' (protocol.replyGoal claim) error} (regular : sound.Regular)
    (few : ∀ commitment prompt output proof, (protocol.verify commitment prompt output proof).asExperimentStep.QueryBound queries)
    (nextToken sample prove) :
    SoundForWith (compile protocol nextToken sample prove) (protocol.model.extractor extract) claim (error.compiled queries) :=
  Compiler.Proof.compile_sound regular few

end

/-- **The compiler's commitment binds**, at collisionError, if the anchor's tree is regular, honest anchors have its shape, the extractor reads every
secret off them with the honest answer, of the right length, at every point (Opens) and the honest commitment's queries are bounded. It is the
commitment that binds, not the anchor's root. -/
theorem compilerBinds {Name Secret : Type} {part : Committed Name Secret} {extract : Oracle → Option Secret} {pieces : List Bytes}
    {queries : ℕ} (opens : part.Opens extract)
    (few : ∀ secret randomness, (part.commit pieces secret randomness).asExperimentStep.QueryBound queries) :
    Binds (part.commit pieces) (part.extractor extract) fun q => collisionError (q + queries) :=
  Proof.commitBinds opens few

end FlashProve.Final
