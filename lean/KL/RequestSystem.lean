-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestSystem.lean: the verifier of a request with bits, under the keys for batch and one-time files, and what it means that a request holds. -/
import KL.RequestGame
import KL.FinalOnceSets
noncomputable section
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler VerifiableInference OnRequest
open scoped Classical
variable {Mode Tag W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) (allows : Mode → List Token → Bool)
/-- The slot that the request's file names. -/
def slot (proof : Y.Proof) : ℕ := number ((proof.2.2.1.client.drop 1).take 4)
/-- **Verify.** Score and temperature are allowed; seals, commit proofs, links and batch pass under both commitments; the request's file opens its slot to these texts; and one more file opens the slot's bits. -/
def verifyRequest (told : Commitment × Commitment) (request : Request) (proof : Y.Proof) (opening : Bytes) : Check Unit := do
  guard (allows proof.1.1 request.prompt ∧ proof.2.2.1.safeguardCommitment = told.2)
  let batch ← Y.batch told proof
  asClient _ false request.prompt request.reply proof.2.2.1.client batch
  guard ((← (modes.at proof.1).slotRead batch opening) = (Y.slot proof, request.bits))
/-- Verify on a request that is given by its slot in the batch, without its texts. -/
def verifyCommitted (told : Commitment × Commitment) (slot bits : ℕ) (proof : Y.Proof) (opening : Bytes) : Check Unit := do
  let batch ← Y.batch told proof
  guard ((← (modes.at proof.1).slotRead batch opening) = (slot, bits))
def verifier : Verifier := ⟨Mode, Y.Proof × Bytes, (·.1.1.1), fun told request proof => do pure (← (Y.verifyRequest allows told request proof.1 proof.2).run).isSome⟩
end KL.Paths.Outer
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference OnRequest
namespace PublicFiles
variable (files : PublicFiles)
/-- The files list the prompt's score and temperature. -/
def allows (prompt : List Token) : Bool := files.schedules.allows prompt
/-- **The verifier.** A proof names its places. -/
def requestVerifier : Verifier := (files.outer.verifier fun _ => files.allows).underRule endRule
/-- **The relation**: the score is allowed, the reply meets the decoding rule at this score, and the bits are those of the safeguards. -/
def Holds (weights : files.Weights) (safeguard : files.Safeguard) (request : OnRequest.Request) : Prop :=
  files.allows request.prompt ∧ files.ValidOutput weights request.prompt request.reply ∧ files.IsVerdict weights safeguard request.prompt request.reply request.bits
end PublicFiles
/-- **The Lean verifier**, with BLAKE2b for the hash function. -/
def verifies (files : PublicFiles) (commitments : Commitment × Commitment) (request : OnRequest.Request) (proof : files.KeyedProof) (opening : Bytes) : Bool :=
  (files.requestVerifier.verify commitments request (proof, opening)).evaluate blake2b
/-- The same on a request that is given by its slot, without its texts. -/
def verifiesCommitted (files : PublicFiles) (commitments : Commitment × Commitment) (slot bits : ℕ) (proof : files.KeyedProof) (opening : Bytes) : Bool :=
  (Check.at (endRule.on blake2b) (files.outer.verifyCommitted commitments slot bits proof opening)).isSome
namespace Rooms
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
/-- A proof names its room and places. -/
def requestVerifier : Verifier := (rooms.outer.verifier fun places => (rooms.setup places.1).allows).underRule endRule
/-- The reply is valid in every room that takes the request; score and bits are those of the proof's room. -/
def Holds (places : rooms.Places) (weights : rooms.Weights) (safeguard : rooms.Safeguard) (request : OnRequest.Request) : Prop := let room := rooms.setup places.1
  room.allows request.prompt ∧ rooms.ValidOutput weights request.prompt request.reply ∧ room.IsVerdict (weights.at places.1) (safeguard.at places.1) request.prompt request.reply request.bits
end Rooms
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- A proof names its kit. Each kit's safeguard has a commitment that is told ahead. -/
abbrev requestVerifier : Verifier (Fin (last + 1) → Commitment) := Verifier.among fun kit => (sets kit).requestVerifier
/-- The request holds in the proof's kit, and the reply is valid in all kits with its function. -/
def Holds (key : Σ kit, (sets kit).Places) (weights : Weights sets) (safeguards : ∀ kit, Option (sets kit).Safeguard) (request : OnRequest.Request) : Prop :=
  ValidAs sets key.1 weights request.prompt request.reply ∧ ∃ safeguard ∈ safeguards key.1, (sets key.1).Holds key.2 (weights.1 key.1) safeguard request
end Sets
end KL.Final
