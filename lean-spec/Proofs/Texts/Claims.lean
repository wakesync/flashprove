-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Faithful
import Proofs.Checks.PlacementEq
import Proofs.Surface.Digests
import Proofs.Texts.Defs

/-! Frames, constants and lists of a text, against the implementation's. -/

noncomputable section
open scoped Classical
namespace Proofs.Texts
open Statements KL.Final

theorem frames_eq (files : ParsedVerifierDescription) (i) : files.iop.weights.label = (files.rooms.setup i).schedules.model.frame ∧
    files.iop.safeguard.label = (files.rooms.setup i).schedules.guard.frame :=
  ⟨congrArg (·.frame) (files.alike i).programs.1.symm, congrArg (·.frame) (files.alike i).programs.2.1.symm⟩

end Proofs.Texts
