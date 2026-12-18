-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedSystem.lean: the verifier under a key. It takes the index's seal, checks it, and opens the index under the seal's root. -/
import KL.RoomsSystem
import KL.PathsFormed
namespace KL.Paths.Sealing
open FlashProve.Compiler VerifiableInference
variable {Mode Tag W S V : Type} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes)
/-- The bit check without the test that all slots are opened. -/
def readSome (cs : Commitment × Commitment) (proof : X.Proof) (evidence : List Bytes) : Check (List (ℕ × V)) :=
  X.batch cs proof >>= fun b => guard (evidence.length ≤ (modes.at proof.1).slots) >>= fun _ => evidence.mapM ((modes.at proof.1).slotRead b)
def bitCheckSome (textOnly : Bool) : BitCheck :=
  { X.bitCheck textOnly with read := fun cs (shared : X.Proof) (evidence : List Bytes) => do let verdicts ← (X.readSome cs shared evidence).run; pure fun slot => (verdicts.bind (·.lookup slot)).map (shared.1.1, ·) }
end KL.Paths.Sealing
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
noncomputable section
namespace PublicFiles
variable (files : PublicFiles)

/-! ## The protocol under a key -/

/-- The bytes that name the index's rows. Its ID and its sample hash them. -/
def indexFrame : Bytes := files.schedules.indexFrame
/-- A batch hashes the index's ID and sample, the tag, behind its program's first bytes. -/
abbrev tagged : Modes (files.Places × Tag) files.Weights files.Safeguard ℕ := files.kernel.taggedModes files.schedules.describe.length files.kernel.bareKinds id
/-- The check of a seal, the key that a seal gives, and the honest indexer. -/
def sealing : Paths.Sealing files.tagged := files.kernel.sealing files.schedules.describe.length files.indexFrame files.kernel.bareKinds id
/-- The schedule has the form that a key asks. -/
def Formed : Prop := files.kernel.Formed
/-- Both define the same rows, under one code. -/
def SameIndex (other : PublicFiles) : Prop := (files.kernel.indexSizes, files.kernel.index.words) = (other.kernel.indexSizes, other.kernel.index.words) ∧
  ∀ string places places', (files.kernel.at string).trueRows places = (other.kernel.at string).trueRows places'
/-- A proof carries places and tag, the seal, its files, and links or none. -/
abbrev KeyedProof : Type := files.sealing.Proof
def keyedVerify (commitment : Commitment) (prompt output : List Token) (proof : files.KeyedProof) : DeterministicOracleAlgorithm Bool :=
  DeterministicOracleAlgorithm.underRule endRule do pure (← (files.sealing.check false commitment prompt output proof).run).isSome
abbrev KeyedProver : Type := let Randomness := files.tagged.model.Randomness
  RandomizedOracleAlgorithm Randomness × (files.Weights → Randomness → List Token → List Token → RandomizedOracleAlgorithm files.KeyedProof)
/-- **The argument system under a key.** Commitment and extractor are those of the system that holds the index. -/
def keyedSystem (prover : files.KeyedProver) : ArgumentSystem :=
  (files.sealing.system (fun weights prompt => files.nextToken weights prompt.tail) prover.1 prover.2).underRule endRule
def keyedBitCheck : BitCheck := (files.sealing.bitCheck false).underRule endRule
/-- The same, with files for some slots only. -/
def keyedBitCheckSome : BitCheck := (files.sealing.bitCheckSome false).underRule endRule
def IsKeyedReading (weights : files.Weights) (safeguard : files.Safeguard) (prompt output : List Token) (reading : files.keyedBitCheck.Reading) : Prop :=
  files.IsVerdict weights safeguard prompt output reading.2
end PublicFiles
/-- **The Lean verifier under a key**, with BLAKE2b for the hash function. -/
def keyedVerifier (files : PublicFiles) (commitment : Commitment) (prompt output : List Token) (proof : files.KeyedProof) : Bool :=
  (files.keyedVerify commitment prompt output proof).evaluate blake2b
def keyedBitsRead (files : PublicFiles) (commitments : Commitment × Commitment) (proof : files.KeyedProof) (evidence : List Bytes) : ℕ → Option (files.Places × ℕ) :=
  (files.keyedBitCheck.read commitments (files.keyedBitCheck.shared proof) evidence).evaluate blake2b
/-- After so many hash queries of the adversary and checks of proofs, for one setup and for rooms. The terms are for a lucky round, for each check with its seal, for collisions,
for the rule that ends a search for work, and for a public string at which a listed check matrix is poor. -/
def keyedErrorForMany (queries checks : ℕ) : ℝ≥0∞ :=
  queries / 2 ^ 128 + 47 * checks / 2 ^ 125 + 2 * collisionError (queries + checks * 2 ^ 49) + 1 / 2 ^ 250 + setupError
def keyedError (queries : ℕ) : ℝ≥0∞ := keyedErrorForMany queries 1

/-! ## Rooms under keys: each has an index of its own -/

namespace Rooms
variable {shared : ℕ → Bool} (rooms : Rooms shared)
def tagged : Modes (rooms.Places × Tag) rooms.Weights rooms.Safeguard ℕ :=
  { (rooms.setup 0).protocols with Name := ℕ, Proof := ProofFiles, batch m := (rooms.setup m.1.1).tagged.batch (m.1.2, m.2) }
def sealing : Paths.Sealing rooms.tagged where
  key m sealed := let own := (rooms.setup m.1.1).sealing.key (m.1.2, m.2) sealed; ⟨own.name, own.shape, own.root, own.rounds⟩
  take m := (rooms.setup m.1.1).sealing.take (m.1.2, m.2)
  make places := (rooms.setup places.1).sealing.make places.2
/-- Each room has the form, the tag stands at one place in all, and rooms with one frame of the index have one index. -/
def Formed : Prop := ∀ room, (rooms.setup room).Formed ∧ (rooms.files room).schedules.describe.length = (rooms.files 0).schedules.describe.length ∧
  ∀ other, (rooms.setup room).indexFrame = (rooms.setup other).indexFrame → (rooms.setup room).SameIndex (rooms.setup other)
abbrev KeyedProof : Type := rooms.sealing.Proof
def keyedVerify (commitment : Commitment) (prompt output : List Token) (proof : rooms.KeyedProof) : DeterministicOracleAlgorithm Bool :=
  DeterministicOracleAlgorithm.underRule endRule do pure (← (rooms.sealing.check false commitment prompt output proof).run).isSome
abbrev KeyedProver : Type := let Randomness := rooms.tagged.model.Randomness
  RandomizedOracleAlgorithm Randomness × (rooms.Weights → Randomness → List Token → List Token → RandomizedOracleAlgorithm rooms.KeyedProof)
def keyedBitCheck : BitCheck := (rooms.sealing.bitCheck false).underRule endRule
def IsKeyedReading (weights : rooms.Weights) (safeguard : rooms.Safeguard) (prompt output : List Token) (reading : rooms.keyedBitCheck.Reading) : Prop :=
  (rooms.setup reading.1.1).IsVerdict (weights.at reading.1.1) (safeguard.at reading.1.1) prompt output reading.2
end Rooms
end
end KL.Final
