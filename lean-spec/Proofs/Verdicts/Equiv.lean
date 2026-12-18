-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Setup.Defs
import Proofs.Verdicts.Defs

/-! `VerdictsAgree` along the maps of secrets and placements. -/

namespace Statements.ParsedVerifierDescription
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} [files.Faithful]

variable (h : files.VerdictsAgree) (p : files.iop.BatchLayout) (w : files.iop.Weights) (g : files.iop.Safeguard)
include h

theorem VerdictsAgree.verdictAt_eq (fits : ∀ i, Proofs.Verdicts.FillerFits (files.contents i).schedules.terms) {texts : List (List Token × List Token)}
    (ok : BatchLayout.Admits p.2 (texts.map fun t => ⟨t.1.tail, t.2, 0⟩)) {slot} (lt : slot < (files.contents p.1).schedules.slots) :
    files.iop.bitsAt p w g texts slot = (files.rooms.setup p.1).shownAt slot
      ((files.rooms.setup p.1).wholeVerdict (files.placeEquiv p.1 p.2) ((files.weightsEquiv w).at p.1) ((files.safeguardEquiv g).at p.1) texts slot) :=
  h.verdictAt fits p w g _ _ rfl rfl _ (files.placeEquiv_same p.1 p.2) texts ok slot lt

end Statements.ParsedVerifierDescription
