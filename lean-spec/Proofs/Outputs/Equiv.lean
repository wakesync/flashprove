-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Outputs.Exact
import Proofs.Outputs.Valid
import Proofs.Setup.Defs

/-! The agreement of outputs, stated with `weightsEquiv`. -/

namespace Statements.ParsedVerifierDescription.OutputsAgree
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} [files.Faithful] (h : files.OutputsAgree) (w : files.iop.Weights)
include h

theorem validOutput_iff (x y) : files.iop.ValidOutput w x y ↔ files.rooms.ValidOutput (files.weightsEquiv w) x y :=
  h.validOutput (files.weightsEquiv_val w) x y

theorem validOutput_room_iff (i x y) : (files.rooms.setup i).ValidOutput ((files.weightsEquiv w).at i) x y ↔
    (files.rooms.setup i).WellFormed x y ∧ files.iop.ValidOutput w x y :=
  h.validOutput_room (files.weightsEquiv_val w) i x y

end Statements.ParsedVerifierDescription.OutputsAgree
