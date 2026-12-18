-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompilerService.lean: parts of the compiler's service. For any family of protocols, one for each mode: the honest provers of the
interactive oracle proofs, the additions and writers, the files on the commitments and of a batch, and the receipt.
-/
import Face.CompilerProver
import Face.ProofService

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace FlashProve.Compiler
open VerifiableInference
variable {T : ServiceTypes} {Safeguard Verdict : Type} (protocol : T.Mode → Protocol T.Weights Safeguard Verdict)

/-! ## 1. What the compiler is given beside the protocols -/

/-- The provers of the interactive oracle proofs. The first two fields are strategies; they cannot query the hash function. A tape is
the prover's randomness for one batch. It is drawn without the secrets and the requests. -/
structure Strategies (Secrets : Type) (Tape : T.Mode → Type) where
  committers : ∀ mode, Secrets → T.Randomness → (protocol mode).Committers
  strategy : ∀ mode, Secrets → T.Randomness → Tape mode → List (List Token × List Token) → (protocol mode).Prover
  /-- The slot of the request with this number. -/
  slot : ∀ {mode}, Tape mode → ℕ → ℕ
  /-- It may query the hash function. -/
  seededTape : ∀ mode, RandomizedOracleAlgorithm (Tape mode)

/-- Programs that make whole files, parts of which the service overwrites. They may hold the secrets, get the randomness and the
tape, and query the hash function without bound, so they can compute the compiled files themselves. For a batch they also give a
name for each slot, a string that enters the coins. -/
structure Additions (T : ServiceTypes) (announced : T.Announcement) (Tape : T.Mode → Type) where
  State : Type
  start : T.Randomness → RandomizedOracleAlgorithm (T.Published announced × State)
  batch : State → ∀ mode, List ClientRequest → Tape mode →
    RandomizedOracleAlgorithm ((ℕ → Bytes) × T.BatchFile × (ℕ → T.Package) × State)
  part : State → ℕ → T.Ask → RandomizedOracleAlgorithm (Option T.Part × State)

/-- How the compiled files are written over those of the additions. These functions get no secret and cannot query the hash function. They are
arbitrary: one that drops the compiled files is excluded only by completeness. -/
structure Writers (T : ServiceTypes) where
  withFiles : {announced : T.Announcement} → T.Published announced → List ProofFiles → T.Published announced
  withBatch : T.BatchFile → Bytes → T.BatchFile
  withProof : T.Package → ProofFiles → T.Package
  withBitCheck : T.Part → ProofFiles × List Bytes → T.Part

/-! ## 2. The machine -/

variable {protocol} {Secrets : Type} {Tape : T.Mode → Type} (side : Strategies protocol Secrets Tape)

/-- The commitment, and the files on the commitments for each copy, a masked encoding of the secret that batches open. -/
def Strategies.release (mode : T.Mode) (secrets : Secrets) (randomness : T.Randomness) :
    DeterministicOracleAlgorithm (Commitment × List ProofFiles) := do
  let (model, safeguard) ← (protocol mode).release (side.committers mode secrets randomness)
  pure (model.commitment, (List.range' 1 (protocol mode).model.copies).map fun copy =>
    ⟨model.weightsFile, model.namesFile copy, [], [], safeguard.commitment, safeguard.weightsFile, safeguard.namesFile copy⟩)

def Strategies.prove (mode : T.Mode) (secrets : Secrets) (randomness : T.Randomness) (tape : Tape mode)
    (requests : List (List Token × List Token)) (names : ℕ → Bytes) : DeterministicOracleAlgorithm (ℕ → ProofFiles × Bytes) :=
  (protocol mode).prove (side.committers mode secrets randomness) (side.strategy mode secrets randomness tape requests) names

/-- The hash of the file of the batch, the root of the slots (32 bytes after two bytes of options), and the slot with the seal of
its name (4 and 32 bytes after one byte), by the layout in which Protocol.writeBatch and Protocol.prove write these files. -/
def receipt (digest : Bytes) (files : ProofFiles) : ProofFiles :=
  ⟨[], [], [], digest ++ (files.batch.drop 2).take 32 ++ (files.client.drop 1).take 36, fun _ => false, [], []⟩

end FlashProve.Compiler
