-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Iop.Soundness

/-! Soundness, for any scope whose outputs and verdicts agree with the implementation's. -/

namespace Proofs.Iop
open Statements Proofs.Games
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) [files.Wide]

theorem soundWith (O : files.OutputsAgree) : SoundWith files.iop files.extractor finalSoundnessError :=
  soundWith_weaken (files.soundWith_of O files.idleRoomsProver (KL.Final.Rooms.Once.soundness _ files.roomsFormedOnce _).1) keyed_le_final

theorem binds : BindsWith files.iop.commit files.extractor finalSoundnessError ∧
    BindsWith files.iop.commitSafeguard files.safeguardExtractor finalSoundnessError :=
  ⟨bindsWith_weaken files.commitsBind.1 binding_le_final, bindsWith_weaken files.commitsBind.2 binding_le_final⟩

end Proofs.Iop
