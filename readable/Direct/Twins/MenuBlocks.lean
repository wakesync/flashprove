-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of Protocol/Hiding/Blocks. -/
import Direct.TwinOver
import Direct.Twins.MenuKinds
import Direct.Twins.Layer
import Protocol.Hiding.Blocks
noncomputable section
namespace Readable.Direct
open Model Menu
instance plainIntsNorm : Plain KL.Ints.Norm := {}
instance plainReach : Plain Reach := {}
twin_page Protocol.Hiding.Blocks
twin_over Site.innerNorm
end Readable.Direct
