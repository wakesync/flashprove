-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedSealing.lean: sealers that meet the premises of statement 6 for sealed files under keys. After KL/FinalSealedRooms. -/
import KL.FinalKeyedSealedRooms
import KL.FinalKeyedAnyMet
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
theorem Proof.deepKeying_few (setup : Setup) (statement) : Few (keying setup.schedules statement (Tie.indexDigest setup.schedules)) 34 Any := keying_fewer _ _ (Tie.index_few setup.listed.2.1.1)
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (read : rooms.Read)
/-- Read.sealing, where the hash function also gives the digests of each index's data. -/
def Read.keyedSealing : DeterministicOracleAlgorithm rooms.Seal := do
  let T := (rooms.files 0).schedules
  let own ← (List.finRange _).mapM fun room => do
    let U := (rooms.files room).schedules; let keyed ← keying U (read.statement room) (Tie.indexDigest U)
    pure (← firstUnder (read.texts room) { U with states := keyed.1, indexFrame := keyed.2 } 2 64, keyed)
  pure ⟨← modelFraming T (rooms.files 0).layout ((rooms.setup 0).modelPart (read.statement 0)), ← guardFraming T (rooms.files 0).layout ((rooms.setup 0).part (read.statement 0)), ← firstUnder (read.texts 0) T 0 128, ← firstUnder (read.texts 0) T 1 128,
    (own.getD · default |>.1), (own.getD · default |>.2.1), (own.getD · default |>.2.2), none⟩
end Rooms
end KL.Final
