-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceSystem.lean: the verifier under keys for the batch and for the one-time files. It checks each seal against the true rows and opens the indexes. A commit program without an index is taken too; the verifier then reads its tape itself. -/
import KL.FinalKeyedSystem
import KL.PathsOuterSystem
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
noncomputable section
namespace PublicFiles
variable (files : PublicFiles)
/-- The bytes that name the rows of the model's and the safeguard's one-time index. -/
def onceFrame (guard : Bool) : Bytes := bif guard then files.schedules.guard.indexFrame else files.schedules.model.indexFrame
/-- The checks of all seals, the keys that they give, and the honest indexers. -/
def outer : Paths.Outer files.tagged := files.kernel.outer files.onceFrame files.schedules.describe.length files.indexFrame files.kernel.bareKinds id
/-- Batch and one-time programs have the form that keys ask; if both one-time programs have an index, their frames differ from each other and from the batch's. -/
def FormedOnce : Prop := files.Formed ∧ files.kernel.FormedOnce ∧ ((∀ guard, files.kernel.hasIndex guard) → files.onceFrame false ≠ files.onceFrame true) ∧ ∀ guard, files.kernel.hasIndex guard → files.onceFrame guard ≠ files.indexFrame
/-- The proof's bytes pack the batch's seal and the tags and seals of the one-time programs. -/
def onceVerify (commitment : Commitment) (prompt output : List Token) (proof : files.KeyedProof) : DeterministicOracleAlgorithm Bool :=
  DeterministicOracleAlgorithm.underRule endRule do pure (← (files.outer.check false commitment prompt output proof).run).isSome
/-- **The argument system under keys.** Commitment and extractor are those of the system that holds the indexes. -/
def onceSystem (prover : files.KeyedProver) : ArgumentSystem :=
  (files.outer.system (fun weights prompt => files.nextToken weights prompt.tail) prover.1 prover.2).underRule endRule
def onceSystemAtClass (prover : files.KeyedProver) (scoreClass : ℕ) : ArgumentSystem := behind (files.onceSystem prover) [scoreClass] files.nextToken
def onceBitCheck : BitCheck := (files.outer.bitCheck false).underRule endRule
def onceBitCheckSome : BitCheck := (files.outer.bitCheckSome false).underRule endRule
end PublicFiles
/-- **The Lean verifier under keys**, with BLAKE2b for the hash function. -/
def onceVerifier (files : PublicFiles) (commitment : Commitment) (prompt output : List Token) (proof : files.KeyedProof) : Bool :=
  (files.onceVerify commitment prompt output proof).evaluate blake2b
def onceBitsRead (files : PublicFiles) (commitments : Commitment × Commitment) (proof : files.KeyedProof) (evidence : List Bytes) : ℕ → Option (files.Places × ℕ) :=
  (files.onceBitCheck.read commitments (files.onceBitCheck.shared proof) evidence).evaluate blake2b
namespace Rooms
variable {shared : ℕ → Bool} (rooms : Rooms shared)
/-- Each room has its batch's index; the one-time programs and their indexes are those of room 0. -/
def outer : Paths.Outer rooms.tagged := let first := rooms.setup 0; let own (places : rooms.Places) := (rooms.setup places.1).kernel.ownLength
  { inner := rooms.sealing, own m sealed := sealed.take (own m), once m := first.kernel.onceAtPacked (own m), take m := first.kernel.takePacked first.onceFrame (own m)
    make := first.outer.make, pack _ sealed made := sealed ++ first.kernel.stampsOf made false ++ first.kernel.stampsOf made true, keys := first.outer.keys, direct := first.outer.direct }
def FormedOnce : Prop := rooms.Formed ∧ ∀ room, (rooms.setup room).FormedOnce ∧ (rooms.setup room).onceFrame = (rooms.setup 0).onceFrame
def onceVerify (commitment : Commitment) (prompt output : List Token) (proof : rooms.KeyedProof) : DeterministicOracleAlgorithm Bool :=
  DeterministicOracleAlgorithm.underRule endRule do pure (← (rooms.outer.check false commitment prompt output proof).run).isSome
def onceSystem (prover : rooms.KeyedProver) : ArgumentSystem := (rooms.outer.system (fun _ _ => none) prover.1 prover.2).underRule endRule
def onceSystemAtClass (prover : rooms.KeyedProver) (scoreClass : ℕ) : ArgumentSystem := behind (rooms.onceSystem prover) [scoreClass] rooms.nextToken
def onceBitCheck : BitCheck := (rooms.outer.bitCheck false).underRule endRule
def onceBitCheckSome : BitCheck := (rooms.outer.bitCheckSome false).underRule endRule
end Rooms
end
end KL.Final
