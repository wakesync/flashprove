-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.Slim
import Statements.Code.PublishedBoxes
import Statements.Code.SlotsBoxes
set_option autoImplicit false
namespace Statements.Surface

/-- The black box of the published protocols. -/
noncomputable def publishedProtocols (files : AuxiliaryFiles) : PublishedProtocols :=
  fun name => ((Statements.publishedProtocols files).protocol name.old).slim

/-- The black box of the explicit verifiers. -/
def explicitVerifier (files : AuxiliaryFiles) : ProtocolName → ExplicitVerifier :=
  fun name i layout key C C' π => Statements.explicitSlotVerifier files name.old false i layout key C ⟨π.weights, π.safeguard, C', π.batch, []⟩

/-- The black box of the safeguard bits that provers place in each slot. -/
noncomputable def publishedSlotBits (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := (publishedProtocols files name).iop
    P.BatchLayout → P.Secrets → List (List Token × List Token) → (slot : ℕ) → ℕ :=
  fun p x => ((Statements.publishedProtocols files).protocol name.old).iop.bitsAt p x.weights x.safeguard

end Statements.Surface
