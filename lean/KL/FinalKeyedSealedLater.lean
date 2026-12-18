-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedSealedLater.lean: statement 5 for sealed files under keys, where a client's files are shown later. After KL/FinalKeyedShown and KL/FinalShownMore. -/
import KL.FinalKeyedSealedRooms
import KL.FinalKeyedShown
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference
open scoped ENNReal Classical
variable {setup : Setup} {kinds} {rooms : Rooms kinds}

/-! ## Proofs -/
namespace Keyed.Proof
theorem pastesUnder (formed : setup.Formed) (bytes made cs mode files links) : ((setup.sealingUnder bytes).paste made cs mode files links).asExperimentStep.AsksOnly (¬ HasUse [6, 23, 24, 26] ·) :=
  SealsApart.paste_asks (Spun.formedNamed _ formed) ((Final.Proof.checked setup.accepted).1.renamed ..) ..
theorem blindUnder (formed : setup.Formed) (bytes) : Blind (setup.addingUnder bytes) := fun _ _ _ => blind_then (blind_then (pastesUnder formed ..))
theorem blindRoomsUnder (formed : rooms.Formed) (bytes) : Blind (rooms.addingUnder bytes) := fun _ m _ => blind_then (blind_then (by
  rw [Sealing.paste, Rooms.Keyed.Proof.rewriteUnder]; exact pastesUnder (formed m.1).1 ..))
end Keyed.Proof
end KL.Final
