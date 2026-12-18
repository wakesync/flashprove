-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of Protocol/Hiding/Cuts. -/
import Direct.Twins.MenuKinds
import Direct.Twins.MenuGadgets
import Protocol.Hiding.Cuts
noncomputable section
namespace Readable.Direct
open Model Menu Hybrid
instance hybridBounds : Plain Bounds := {}
twin_page Protocol.Hiding.Cuts
end Readable.Direct
