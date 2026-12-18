-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedSetsSealed.lean: a sealer for kits under keys, and soundness for kits whose files are sealed under the hash function of the game. -/
import KL.FinalKeyedSealing
import KL.FinalKeyedSets
import KL.FinalShared
import KL.FinalOwnKitsSealed
noncomputable section
namespace KL.Final
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace Beside
variable {J : Beside} (read : ∀ kit, (J.sets kit).Read)
/-- Each kit is sealed as alone, and takes the frames of its masters. -/
def keyedSealing : DeterministicOracleAlgorithm J.Seal := do
  let bytes ← Sets.inTurn fun kit => (read kit).keyedSealing
  pure ⟨fun kit => { bytes kit with frame := (bytes 0).frame, safeguardFrame := (bytes (J.keeper (J.guardOf kit))).safeguardFrame }, fun kit => ⟨rfl, by dsimp only; rw [J.keeps]⟩⟩
end Beside
end KL.Final
