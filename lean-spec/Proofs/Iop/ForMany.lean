-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.SoundWithBits
import Proofs.Iop.Main

/-! Soundness over many proofs, with the page's main error. -/

open scoped ENNReal
namespace Proofs.Iop
open Statements Proofs.Games
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) [files.Wide]

theorem soundForMany (O : files.OutputsAgree) : SoundForManyWith files.iop files.extractor soundnessErrorForMany := by
  rw [soundnessErrorForMany_eq]
  exact files.soundForManyWith_of O files.idleRoomsProver (KL.Final.Rooms.Once.soundnessForManyProofs _ files.roomsFormedOnce files.idleRoomsProver _ anyPrompts_length).1

theorem soundOnRequests (O : files.OutputsAgree) (V : files.VerdictsAgree) :
    SoundOnRequests files.iop files.extractor files.safeguardExtractor soundnessErrorForMany := by
  rw [soundnessErrorForMany_eq]
  exact files.soundOnRequests_of O V (KL.Final.OnRequests.Proof.manyRooms anyPrompts_length _ files.roomsFormedOnce)

theorem soundWithBits (O : files.OutputsAgree) (V : files.VerdictsAgree) : files.iop.SoundWithBits files.extractor files.safeguardExtractor :=
  ⟨soundForMany files O, files.commitsBind.1, soundOnRequests files O V, files.commitsBind.2⟩

end Proofs.Iop
