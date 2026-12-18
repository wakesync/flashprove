-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsVeil.lean: a card apart: which weights card 8 ranges over, and so what it hides. -/
import KL.CardsPackedHide
import KL.BridgeSharedOnto
namespace KL.Cards
open KL.Klv KL.Bridge KL.Ends KL.Spec

variable (T : Papers) (proofs : Run.Proofs) (laid : Bridge.Setup) (once batch : List Named) (X : Scrolls)
def veilFaults : List String := pairOnto T laid
/-- The weights as the branch reads them. -/
abbrev read (x : (pairOf T laid).Secrets) : Tensors := laid.at .weight x.1.1 x.1.1
end KL.Cards
