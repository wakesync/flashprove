-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSealedRoomsArgument.lean: statement 6 for rooms whose files are sealed under the hash function of the game. After KL/FinalSealedArgument. -/
import KL.FinalSealedRooms
import KL.FinalSealedArgument
noncomputable section
namespace KL.Troupe
open FlashProve FlashProve.Compiler VerifiableInference
variable {p : ℕ} [Big p] {I : Type} (C : Troupe p I) (first : C.Mode) (blank : C.Secrets) (trees : ℕ)
def firstUnder (x : Names C.Mode) : C.Mode → Protocol C.S.model.Weights C.S.Bare ℕ := (C.named x).firstAt
/-- The compiled honest side under other bytes. -/
def dressedUnder (x : Names C.Mode) : Honest (T := C.dressedTypes) (C.firstUnder x) C.Secrets (fun _ => C.S.Reel C.H × Salts) ℕ := (C.named x).dressed first blank (fun _ => True) trees
end KL.Troupe
namespace KL.Final.Rooms
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference CommitAndProve PublicFiles
open scoped ENNReal Classical
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (staff : rooms.Staff) (sealer : DeterministicOracleAlgorithm rooms.Seal) (seat : List Token × List Token → rooms.Places)
/-- The weights that 22 extracts under some bytes for some room. -/
def sealedExtractor (rooms : Rooms kinds) (commitment : Commitment) (log : QueryLog) : Option rooms.Weights :=
  if found : ∃ weights : rooms.Weights, ∃ picked : Picked, (∃ room, picked.setup = rooms.setup room) ∧ weights.1 ∈ (picked.weights commitment log).map (·.1) then some found.choose else none
/-- The bytes give each room files among those of 22, which pass their tie at every hash function. -/
def Ties : Prop := ∃ pick : rooms.Seal → rooms.Room → Picked, ∀ hash room, let bytes := sealer.evaluate hash; let picked := pick bytes room
  picked.setup = rooms.setup room ∧ picked.seal = bytes.at room ∧ picked.tie.evaluate hash = true
theorem sealing_ties (read : rooms.Read) : read.sealing.asExperimentStep.QueryBound 1160 ∧ Ties read.sealing := by
  let P (x : rooms.Seal) (i) (y : Picked) := y.setup = rooms.setup i ∧ y.seal = x.at i ∧ y.texts = read.texts i ∧ y.statement = read.statement i
  have some hash i : ∃ y, P (read.sealing.evaluate hash) i y := Proof.sealing_picks read hash i
  have : Nonempty Picked := (some blake2b 0).nonempty
  refine ⟨Proof.sealing_few read, fun x i => Classical.epsilon (P x i), fun hash i => ?_⟩
  have k := Classical.epsilon_spec (some hash i)
  refine ⟨k.1, k.2.1, ?_⟩
  rw [Picked.tie, Picked.part, Picked.modelPart, k.2.2.1, k.2.2.2, show Picked.files _ = _ from congrArg₂ (fun one : Setup => one.sealed) k.1 k.2.1, k.1]; exact Proof.sealing_tied read hash i
end KL.Final.Rooms
